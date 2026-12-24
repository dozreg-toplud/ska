import lemmas.Total.PreOptN
import lemmas.Total.PreGraph
import lemmas.RunS.RunVwKit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view of the walk from a scope: the end derivation (track V, run one, 2026-12-23)

The fields `view` of `PreOptRest` / `PreOptNRest` (`lemmas/Total/WalkPreNRest.lean`) ask the four path clauses
`GInv (fun _ => False) G 0` of the view `G = preView nex s` / `preViewN nex s` of what the walk hands back.  This
file derives them from clauses that speak of no path:

* **`Scope G Av`** (SCOPE): `Av o r` reads "the register `r` is owed to the block `o` from above".  Two local
  clauses: `edge` (what is owed to the target of a jump is owed to the jumping block or defined in it) and `read`
  (a register read at a place of a block is owed to the block, is a parameter of it, or is the destination of an op
  in front of the place).  It is a post-fixpoint of the liveness equations, so the least `Av` is "live at the entry
  of `o`"; no path is named.
* **`OnceAll G`** (ONCE-ALL): a register has one defining place among ALL the blocks of `G`, reached or not.
* **`ParBelow G Dn`** (PAR-BELOW) and **`Sep Av Dn`** (SEP): `Dn o r` reads "`r` is a parameter of a block at or
  below `o`" (holds at the block of the parameter, closed against the jumps); nothing owed to a block is a parameter
  at or below it.  The clause `down` and the field `psrc` come from these (`downG_of_scope`, `noPar_below`): a
  register read at a place and no parameter of its own block is owed from above or defined by an op in front, so
  by (SEP) and (ONCE-ALL) it is no parameter of a block below.

`gInv_of_scope`: a scope that owes nothing to the entry, (ONCE-ALL) and `down` give `GInv In G e` for every `In`.
The path reasoning of the fields is all here (`Scope.above`: on a path from the entry, a register owed to the last
block is defined by a block earlier on the path).

`Scope.addEntry`, `ParBelow.addEntry`: block 0 of the view (it fills the sure need and hops to the jump handed
back) on top of the clauses of the other blocks, when the scope owes to the target of the jump handed back only
registers of the sure need and the jump passes no argument (`Post.th_args`).

**The end derivations**: `preViewN_gInvT` (mono `|`, the field `view` of `PreOptNRest`), `preView_gInvT` (mono `&`,
the field `view` of `PreOptRest`), `preViewN_psrcT` (the field `psrc` of `PreOptNRest`).  Their hypotheses are the
clauses (`ViewScopeP`, `OnceAll`, and for `psrc` (REQ-PAR)) and named existing posts: `nex.th.args = []`
(`Post.th_args`), `TermOK s.g` (`lemmas/Total/Term.lean`: the label 0 names no block, every target is a block, the
rank), "the jump handed back goes to a block" (`Post.th_blk`), and for `psrc` "the head of an open soft call is not
the label 0" (`CallShape.pos` of `SoftInv.shape`).

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## The clauses -/

/-- **(ONCE-ALL)**: a register has one defining place among all the blocks, reached or not. -/
def OnceAll (G : BG) : Prop := ∀ r p p', GDefSite G r p → GDefSite G r p' → p = p'

/-- The clause `down` of `GInv`, by itself. -/
def DownG (G : BG) : Prop := ∀ y b j, G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args →
  ∀ z bz, GFrom G j.there z → G z = some bz → r ∉ bz.par

/-! ## Paths -/

/-- **On a path from the entry, a register owed to the last block is defined by a block earlier on the path**,
when nothing is owed to the entry. -/
theorem Scope.above {G : BG} {Av : Nat → Nat → Prop} (hS : Scope G Av) {e : Nat} (he : ∀ r, ¬ Av e r) :
    ∀ {l : List Nat}, GPath G e l → ∀ o p, l = o :: p → ∀ r, Av o r →
      ∃ o' ∈ p, ∃ b', G o' = some b' ∧ r ∈ blockDefs b' := by
  intro l h
  induction h with
  | start =>
    intro o p e1 r hr
    cases e1
    exact absurd hr (he r)
  | @step p1 o1 b j hp hb hj ih =>
    intro o p e1 r hr
    cases e1
    rcases hS.edge o1 b j hb hj r hr with h1 | h1
    · obtain ⟨o', ho', b', hb', hr'⟩ := ih o1 p1 rfl r h1
      exact ⟨o', List.mem_cons_of_mem _ ho', b', hb', hr'⟩
    · exact ⟨o1, List.mem_cons_self, b, hb, h1⟩

/-- A block reached from the last block of a path is the last block of a path. -/
theorem gPath_of_gFrom {G : BG} {e x z : Nat} (h : GFrom G x z) :
    ∀ p, GPath G e (x :: p) → ∃ p', GPath G e (z :: p') := by
  induction h with
  | refl x => exact fun p hp => ⟨p, hp⟩
  | step hb hj _ ih => exact fun p hp => ih _ (GPath.step hp hb hj)

/-- **The clause `first`** from a scope that owes nothing to the entry (with no use of `GDefd`). -/
theorem Scope.first {G : BG} {Av : Nat → Nat → Prop} (hS : Scope G Av) {e : Nat} (he : ∀ r, ¬ Av e r)
    (o : Nat) (p : List Nat) (b : Blob) (hp : GPath G e (o :: p)) (hb : G o = some b) (i r : Nat)
    (hr : ReadAt b i r) :
    r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ ∃ o' ∈ p, ∃ b', G o' = some b' ∧ r ∈ blockDefs b' := by
  rcases hS.read o b i r hb hr with h | h | h
  · exact Or.inr (Or.inr (hS.above he hp o p rfl r h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **The clause `reads`** from a scope that owes nothing to the entry: a register read in a reached block has a
definition. -/
theorem Scope.reads {G : BG} {Av : Nat → Nat → Prop} (hS : Scope G Av) {e : Nat} (he : ∀ r, ¬ Av e r)
    (o : Nat) (b : Blob) (i r : Nat) (ho : GFrom G e o) (hb : G o = some b) (hr : ReadAt b i r) : GDefd G r := by
  obtain ⟨p, hp⟩ := gPath_of_gFrom (e := e) ho [] GPath.start
  rcases hS.first he o p b hp hb i r hr with h | h | ⟨o', _, b', hb', h⟩
  · exact ⟨o, b, hb, List.mem_append_left _ h⟩
  · refine ⟨o, b, hb, List.mem_append_right _ ?_⟩
    obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
    exact List.mem_filterMap.2 ⟨op, List.mem_of_mem_take hop, hd⟩
  · exact ⟨o', b', hb', h⟩

/-- **The four path clauses from (SCOPE), (ONCE-ALL) and `down`.** -/
theorem gInv_of_scope {G : BG} {Av : Nat → Nat → Prop} {e : Nat} (In : Nat → Prop) (hS : Scope G Av)
    (he : ∀ r, ¬ Av e r) (hU : OnceAll G) (hD : DownG G) : GInv In G e :=
  ⟨hD, fun o p b hp hb i r hr _ => hS.first he o p b hp hb i r hr,
    fun r s s' _ hs _ hs' => hU r s s' hs hs',
    fun o b i r ho hb hr => Or.inl (hS.reads he o b i r ho hb hr)⟩

/-! ## Block 0 of the view -/

/-- **Block 0 on top of a scope**: when block 0 fills the registers `sure` and hops to `th` without arguments, a
scope of the other blocks that owes to the target of `th` only registers of `sure` is a scope of the whole graph
that owes nothing to block 0. -/
theorem Scope.addEntry {G : BG} {Av : Nat → Nat → Prop} {sure : List Nat} {th : Jmp}
    (h0 : G 0 = some ⟨[], fillOps sure, Termin.hop th⟩) (hS : Scope (noZero G) Av)
    (hh : ∀ r, Av th.there r → r ∈ sure) (hth : th.args = []) :
    Scope G (fun o r => o ≠ 0 ∧ Av o r) := by
  refine ⟨fun o b j hb hj r hr => ?_, fun o b i r hb hr => ?_⟩
  · by_cases ho : o = 0
    · subst ho
      rw [h0] at hb
      cases hb
      have hj' : j = th := by simpa [getJmps] using hj
      subst hj'
      refine Or.inr (List.mem_append_right _ ?_)
      show r ∈ (fillOps sure).filterMap aliasDst
      rw [fillOps_dst]
      exact hh r hr.2
    · rcases hS.edge o b j (by rw [noZero_ne G ho]; exact hb) hj r hr.2 with h | h
      · exact Or.inl ⟨ho, h⟩
      · exact Or.inr h
  · by_cases ho : o = 0
    · subst ho
      rw [h0] at hb
      cases hb
      exfalso
      rcases hr with hr | ⟨_, hr⟩
      · cases hd : ((fillOps sure).drop i).head? with
        | none => rw [hd] at hr; cases hr
        | some op =>
          rw [hd] at hr
          have hop : op ∈ fillOps sure := List.mem_of_mem_drop (List.mem_of_mem_head? hd)
          rw [show (Option.map aliasReads (some op)).getD [] = aliasReads op from rfl, fillOps_reads hop] at hr
          cases hr
      · have : finRegs (Termin.hop th) = [] := by
          show Opt.jmpRegs th = []
          unfold Opt.jmpRegs
          rw [hth]; rfl
        rw [this] at hr; cases hr
    · rcases hS.read o b i r (by rw [noZero_ne G ho]; exact hb) hr with h | h
      · exact Or.inl ⟨ho, h⟩
      · exact Or.inr h

/-! ## The two fields -/

/-- **(V-SCOPE) of what the walk hands back**, on a view `G` of it: the blocks of the view other than block 0 have a
scope that owes to the target of the jump handed back only registers of the sure need handed back. -/
def ViewScope (G : BG) (nex : NextL LS) : Prop :=
  ∃ Av : Nat → Nat → Prop, Scope (noZero G) Av ∧ ∀ r, Av nex.th.there r → r ∈ flattenNeed nex.laz.sure.ned

theorem preViewN_zero (nex : NextL LS) (s : GenSf TM) :
    preViewN nex s 0 = some ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩ := if_pos rfl

theorem preView_zero (nex : NextL LS) (s : GenSf TM) :
    preView nex s 0 = some ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩ := if_pos rfl

/-- **THE END DERIVATION, mono `|`, with `down` given** (for a view with parameters). -/
theorem preViewN_gInv_down {nex : NextL LS} {s : GenSf TM} (hV : ViewScope (preViewN nex s) nex)
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = []) (hD : DownG (preViewN nex s)) :
    GInv (fun _ => False) (preViewN nex s) 0 := by
  obtain ⟨Av, hS, hh⟩ := hV
  exact gInv_of_scope _ (hS.addEntry (preViewN_zero nex s) hh hth) (fun r h => h.1 rfl) hU hD

/-- **THE END DERIVATION, mono `&`** (the field `view` of `PreOptRest`): from (V-SCOPE) and (ONCE-ALL) of the view,
`th_args` of the law of the walk, and the clause `down` of the view. -/
theorem preView_gInv {nex : NextL LS} {s : GenSf TM} (hV : ViewScope (preView nex s) nex)
    (hU : OnceAll (preView nex s)) (hth : nex.th.args = []) (hD : DownG (preView nex s)) :
    GInv (fun _ => False) (preView nex s) 0 := by
  obtain ⟨Av, hS, hh⟩ := hV
  exact gInv_of_scope _ (hS.addEntry (preView_zero nex s) hh hth) (fun r h => h.1 rfl) hU hD

/-! ## `down` and `psrc`: parameters at or below a block -/

/-- **(PAR-BELOW)**: `Dn o r`, "the register `r` is a parameter of a block at or below `o`", holds at the block of
a parameter and is closed against the jumps. -/
structure ParBelow (G : BG) (Dn : Nat → Nat → Prop) : Prop where
  here : ∀ o b, G o = some b → ∀ r ∈ b.par, Dn o r
  edge : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ∀ r, Dn j.there r → Dn o r

/-- **(SEP)**: what is owed to a block from above is no parameter at or below it. -/
def Sep (Av Dn : Nat → Nat → Prop) : Prop := ∀ o r, Av o r → ¬ Dn o r

theorem ParBelow.from {G : BG} {Dn : Nat → Nat → Prop} (hB : ParBelow G Dn) {x z : Nat} (h : GFrom G x z) :
    ∀ r, Dn z r → Dn x r := by
  induction h with
  | refl x => exact fun r h => h
  | step hb hj _ ih => exact fun r h => hB.edge _ _ _ hb hj r (ih r h)

/-- **A register read at a place of a block, and no parameter of that block, is no parameter of a block at or
below it.** -/
theorem noPar_below {G : BG} {Av Dn : Nat → Nat → Prop} (hS : Scope G Av) (hB : ParBelow G Dn) (hSep : Sep Av Dn)
    (hU : OnceAll G) {k : Nat} {b : Blob} {i r : Nat} (hb : G k = some b) (hr : ReadAt b i r) (hp : r ∉ b.par)
    {z : Nat} {bz : Blob} (hz : GFrom G k z) (hbz : G z = some bz) : r ∉ bz.par := by
  intro hrz
  rcases hS.read k b i r hb hr with h | h | h
  · exact hSep k r h (hB.from hz r (hB.here z bz hbz r hrz))
  · exact hp h
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_of_mem_take hop)
    have e := hU r (k, some n) (z, none) ⟨b, op, hb, hn, hd⟩ ⟨bz, hbz, hrz⟩
    exact absurd (Prod.mk.inj e).2 (by simp)

theorem rank_from {G : BG} {ρ : Nat → Nat} (hρ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {x z : Nat} (h : GFrom G x z) : ρ z ≤ ρ x := by
  induction h with
  | refl x => exact Nat.le_refl _
  | step hb hj _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hρ _ _ _ hb hj))

theorem jmp_arg_fin {f : Termin} {j : Jmp} (hj : j ∈ getJmps f) {r : Nat} (hr : some r ∈ j.args) :
    r ∈ finRegs f := by
  have h1 : r ∈ Opt.jmpRegs j := List.mem_filterMap.2 ⟨some r, hr, rfl⟩
  cases f <;> simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
  all_goals first
    | (rcases hj with rfl | rfl <;> simp [finRegs, h1])
    | (subst hj; simpa [finRegs] using h1)
    | exact hj.elim

/-- **The clause `down`** from (SCOPE), (PAR-BELOW), (SEP), (ONCE-ALL) and the falling rank. -/
theorem downG_of_scope {G : BG} {Av Dn : Nat → Nat → Prop} (hS : Scope G Av) (hB : ParBelow G Dn)
    (hSep : Sep Av Dn) (hU : OnceAll G)
    (hR : ∃ ρ : Nat → Nat, ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) : DownG G := by
  intro y b j hb hj r hr z bz hz hbz
  by_cases hp : r ∈ b.par
  · intro hrz
    have e := hU r (y, none) (z, none) ⟨b, hb, hp⟩ ⟨bz, hbz, hrz⟩
    have e' : y = z := (Prod.mk.inj e).1
    obtain ⟨ρ, hρ⟩ := hR
    have h1 := hρ y b j hb hj
    have h2 : ρ z ≤ ρ j.there := rank_from hρ hz
    subst e'
    omega
  · exact noPar_below hS hB hSep hU hb (Or.inr ⟨rfl, jmp_arg_fin hj hr⟩) hp (GFrom.step hb hj hz) hbz

/-- **Block 0 on top of (PAR-BELOW) and (SEP)**, when no jump goes to the label 0. -/
theorem ParBelow.addEntry {G : BG} {Av Dn : Nat → Nat → Prop} {sure : List Nat} {th : Jmp}
    (h0 : G 0 = some ⟨[], fillOps sure, Termin.hop th⟩) (hB : ParBelow (noZero G) Dn) (hSep : Sep Av Dn)
    (hZ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → j.there ≠ 0) :
    ParBelow G (fun o r => if o = 0 then Dn th.there r else Dn o r) ∧
      Sep (fun o r => o ≠ 0 ∧ Av o r) (fun o r => if o = 0 then Dn th.there r else Dn o r) := by
  refine ⟨⟨fun o b hb r hr => ?_, fun o b j hb hj r hr => ?_⟩, fun o r h => ?_⟩
  · by_cases ho : o = 0
    · subst ho
      rw [h0] at hb
      cases hb; cases hr
    · show (if o = 0 then Dn th.there r else Dn o r)
      rw [if_neg ho]
      exact hB.here o b (by rw [noZero_ne G ho]; exact hb) r hr
  · have hj0 := hZ o b j hb hj
    have hr' : (if j.there = 0 then Dn th.there r else Dn j.there r) := hr
    rw [if_neg hj0] at hr'
    show (if o = 0 then Dn th.there r else Dn o r)
    by_cases ho : o = 0
    · subst ho
      rw [h0] at hb
      cases hb
      have hj' : j = th := by simpa [getJmps] using hj
      subst hj'
      rw [if_pos rfl]; exact hr'
    · rw [if_neg ho]
      exact hB.edge o b j (by rw [noZero_ne G ho]; exact hb) hj r hr'
  · intro hd
    have hd' : (if o = 0 then Dn th.there r else Dn o r) := hd
    rw [if_neg h.1] at hd'
    exact hSep o r h.2 hd'

/-- **(V-SCOPE) with parameters, of what the walk hands back**, on a view `G` of it: (SCOPE), (PAR-BELOW) and (SEP)
of the blocks of the view other than block 0, and the scope owes to the target of the jump handed back only
registers of the sure need handed back. -/
def ViewScopeP (G : BG) (nex : NextL LS) : Prop :=
  ∃ Av Dn : Nat → Nat → Prop, Scope (noZero G) Av ∧ ParBelow (noZero G) Dn ∧ Sep Av Dn ∧
    ∀ r, Av nex.th.there r → r ∈ flattenNeed nex.laz.sure.ned

theorem ViewScopeP.scope {G : BG} {nex : NextL LS} (h : ViewScopeP G nex) : ViewScope G nex := by
  obtain ⟨Av, Dn, hS, _, _, hh⟩ := h
  exact ⟨Av, hS, hh⟩

/-- **The four path clauses of a view** whose block 0 fills the sure need and hops to the jump handed back, from
(V-SCOPE) with parameters, (ONCE-ALL), `th_args`, "no jump goes to the label 0" and the falling rank. -/
theorem view_gInv {G : BG} {nex : NextL LS}
    (h0 : G 0 = some ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩) (hV : ViewScopeP G nex)
    (hU : OnceAll G) (hth : nex.th.args = [])
    (hZ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → j.there ≠ 0)
    (hR : ∃ ρ : Nat → Nat, ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    GInv (fun _ => False) G 0 := by
  obtain ⟨Av, Dn, hS, hB, hSep, hh⟩ := hV
  have hS' := hS.addEntry h0 hh hth
  obtain ⟨hB', hSep'⟩ := hB.addEntry h0 hSep hZ
  exact gInv_of_scope _ hS' (fun r h => h.1 rfl) hU (downG_of_scope hS' hB' hSep' hU hR)

/-- **THE END DERIVATION, mono `|`, with parameters** (the field `view` of `PreOptNRest`). -/
theorem preViewN_gInvP {nex : NextL LS} {s : GenSf TM} (hV : ViewScopeP (preViewN nex s) nex)
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = [])
    (hZ : ∀ o b j, preViewN nex s o = some b → j ∈ getJmps b.fin → j.there ≠ 0)
    (hR : ∃ ρ : Nat → Nat, ∀ o b j, preViewN nex s o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    GInv (fun _ => False) (preViewN nex s) 0 :=
  view_gInv (preViewN_zero nex s) hV hU hth hZ hR

/-- **THE END DERIVATION, mono `&`, with parameters** (the field `view` of `PreOptRest`). -/
theorem preView_gInvP {nex : NextL LS} {s : GenSf TM} (hV : ViewScopeP (preView nex s) nex)
    (hU : OnceAll (preView nex s)) (hth : nex.th.args = [])
    (hZ : ∀ o b j, preView nex s o = some b → j ∈ getJmps b.fin → j.there ≠ 0)
    (hR : ∃ ρ : Nat → Nat, ∀ o b j, preView nex s o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    GInv (fun _ => False) (preView nex s) 0 :=
  view_gInv (preView_zero nex s) hV hU hth hZ hR

/-- A request op at `k` is of a call whose head is `k`. -/
theorem reqOps_head {soft : TM SoftCall} {k : Nat} {op : Pole} (h : op ∈ reqOps soft k) :
    ∃ o c, HoonMap.get soft o = some c ∧ c.head = k := by
  have key : ∀ p ∈ (TreapMap.tap soft).filter (fun p => p.2.head == k),
      ∃ o c, HoonMap.get soft o = some c ∧ c.head = k := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
    exact ⟨p.1, p.2, (Formalization.Compiler.TreapMap.mem_tap _ p.1 p.2).mp hp1, by simpa using hp2⟩
  unfold reqOps at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, hp, _⟩ := List.mem_flatMap.1 h
    exact key p hp
  · obtain ⟨p, hp, _⟩ := List.mem_flatMap.1 h
    exact key p hp

/-- **THE END DERIVATION OF `psrc`** (the field `psrc` of `PreOptNRest`): from (V-SCOPE) with parameters and
(ONCE-ALL) of the view with soft labels, `th_args`, "no jump goes to the label 0", "the head of an open soft call is
not the label 0" (`CallShape.pos`: `c.head = o + 1`), and (REQ-PAR): the source of a request is no parameter of the
head block of its call. -/
theorem preViewN_psrc {nex : NextL LS} {s : GenSf TM} (hV : ViewScopeP (preViewN nex s) nex)
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = [])
    (hZ : ∀ o b j, preViewN nex s o = some b → j ∈ getJmps b.fin → j.there ≠ 0)
    (hk0 : ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ 0)
    (hQ : ∀ k b0, HoonMap.get s.g.blocks k = some b0 → ∀ op ∈ reqOps s.soft k,
      ∀ r ∈ aliasReads (renPole (unproxy s.g.cond) op), r ∉ b0.par.map (unproxy s.g.cond)) :
    ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
      GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par := by
  obtain ⟨Av, Dn, hS, hB, hSep, hh⟩ := hV
  have hS' := hS.addEntry (preViewN_zero nex s) hh hth
  obtain ⟨hB', hSep'⟩ := hB.addEntry (preViewN_zero nex s) hSep hZ
  intro k op r z bz hop hr hz hbz
  have hk : k ≠ 0 := by
    obtain ⟨o, c, hc, e⟩ := reqOps_head hop
    exact e ▸ hk0 o c hc
  cases hg : preViewN nex s k with
  | none =>
    cases hz with
    | refl => rw [hg] at hbz; cases hbz
    | step hb' _ _ => rw [hg] at hb'; cases hb'
  | some bk =>
    have hg' := hg
    unfold preViewN at hg'
    rw [if_neg hk] at hg'
    obtain ⟨b0, hb0, e⟩ := Option.map_eq_some_iff.1 hg'
    subst e
    have hmem : renPole (unproxy s.g.cond) op ∈ fillOps (entOwn nex s k) ++
        (b0.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++ fillOps (entSoft nex s k) :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ hop)))
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
    refine noPar_below hS' hB' hSep' hU hg (i := i) (Or.inl ?_) (hQ k b0 hb0 op hop r hr) hz hbz
    rw [List.head?_drop]
    simp only [hi, Option.map_some, Option.getD_some]
    exact hr

/-! ## The posts of the walk that the derivation names: `TermOK` -/

/-- **No jump of the view goes to the label 0, and a rank falls along its jumps**, from (TERM) of the blocks of the
walk and "the jump handed back goes to a block". -/
theorem view_term {G : BG} {bl : TM Blob} {bo : Nat} {sure : List Nat} {th : Jmp}
    (h0 : G 0 = some ⟨[], fillOps sure, Termin.hop th⟩) (hG : ViewOf G bl) (hT : TermB bl bo)
    (hb : (HoonMap.get bl th.there).isSome = true) :
    (∀ o b j, G o = some b → j ∈ getJmps b.fin → j.there ≠ 0) ∧
      ∃ ρ : Nat → Nat, ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o := by
  have blk0 : ∀ t, (HoonMap.get bl t).isSome = true → t ≠ 0 := fun t ht e => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
    have := (hT.loc.lab t b hb).1
    omega
  have hZ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → j.there ≠ 0 := by
    intro o b j hob hj
    by_cases ho : o = 0
    · subst ho
      rw [h0] at hob
      cases hob
      have hj' : j = th := by simpa [getJmps] using hj
      subst hj'
      exact blk0 _ hb
    · obtain ⟨b0, hb0, hjj⟩ := hG o b ho hob
      exact blk0 _ ((hT.loc.fin o b0 hb0).tgt _ (hjj j hj))
  refine ⟨hZ, ?_⟩
  obtain ⟨rank, hr⟩ := hT.acyc
  refine ⟨fun o => if o = 0 then rank th.there + 1 else rank o, fun o b j hob hj => ?_⟩
  have hj0 := hZ o b j hob hj
  show (if j.there = 0 then rank th.there + 1 else rank j.there) < (if o = 0 then rank th.there + 1 else rank o)
  rw [if_neg hj0]
  by_cases ho : o = 0
  · subst ho
    rw [h0] at hob
    cases hob
    have hj' : j = th := by simpa [getJmps] using hj
    subst hj'
    rw [if_pos rfl]; omega
  · rw [if_neg ho]
    obtain ⟨b0, hb0, hjj⟩ := hG o b ho hob
    exact hr o b0 hb0 _ (hjj j hj)

theorem preView_viewOf (nex : NextL LS) (s : GenSf TM) : ViewOf (preView nex s) s.g.blocks := by
  intro k b hk hb
  unfold preView at hb
  rw [if_neg hk] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact ⟨b0, hb0, fun j hj => renFin_tgt hj⟩

/-- **THE END DERIVATION, mono `|`** (the field `view` of `PreOptNRest`): the clauses (V-SCOPE) with parameters and
(ONCE-ALL) of the view with soft labels, and the posts `Post.th_args`, `TermOK`, `Post.th_blk`. -/
theorem preViewN_gInvT {nex : NextL LS} {s : GenSf TM} (hV : ViewScopeP (preViewN nex s) nex)
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true) :
    GInv (fun _ => False) (preViewN nex s) 0 :=
  let h := view_term (preViewN_zero nex s) (preViewN_viewOf nex s) hT hb
  preViewN_gInvP hV hU hth h.1 h.2

/-- **THE END DERIVATION, mono `&`** (the field `view` of `PreOptRest`): the clauses (V-SCOPE) with parameters and
(ONCE-ALL) of the view, and the posts `Post.th_args`, `TermOK`, `Post.th_blk`. -/
theorem preView_gInvT {nex : NextL LS} {s : GenSf TM} (hV : ViewScopeP (preView nex s) nex)
    (hU : OnceAll (preView nex s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true) :
    GInv (fun _ => False) (preView nex s) 0 :=
  let h := view_term (preView_zero nex s) (preView_viewOf nex s) hT hb
  preView_gInvP hV hU hth h.1 h.2

/-- **THE END DERIVATION OF `psrc`** (the field `psrc` of `PreOptNRest`): the clauses (V-SCOPE) with parameters,
(ONCE-ALL) and (REQ-PAR), and the posts `Post.th_args`, `TermOK`, `Post.th_blk`, and "the head of an open soft call
is not the label 0" (`CallShape.pos`). -/
theorem preViewN_psrcT {nex : NextL LS} {s : GenSf TM} (hV : ViewScopeP (preViewN nex s) nex)
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hk0 : ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ 0)
    (hQ : ∀ k b0, HoonMap.get s.g.blocks k = some b0 → ∀ op ∈ reqOps s.soft k,
      ∀ r ∈ aliasReads (renPole (unproxy s.g.cond) op), r ∉ b0.par.map (unproxy s.g.cond)) :
    ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
      GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par :=
  preViewN_psrc hV hU hth (view_term (preViewN_zero nex s) (preViewN_viewOf nex s) hT hb).1 hk0 hQ

/-! ## The least scope `Live`, the parameters below `PBel`: the clauses without a certificate -/

/-- **`PBel G o r`**: `r` is a parameter of a block at or below `o` (the least (PAR-BELOW)). -/
def PBel (G : BG) (o r : Nat) : Prop := ∃ z bz, GFrom G o z ∧ G z = some bz ∧ r ∈ bz.par

theorem PBel.parBelow (G : BG) : ParBelow G (PBel G) :=
  ⟨fun o b hb r hr => ⟨o, b, GFrom.refl o, hb, hr⟩,
    fun o b j hb hj r h => by
      obtain ⟨z, bz, hz, hbz, hr⟩ := h
      exact ⟨z, bz, GFrom.step hb hj hz, hbz, hr⟩⟩

theorem PBel.le {G : BG} {Dn : Nat → Nat → Prop} (hB : ParBelow G Dn) {o r : Nat} (h : PBel G o r) : Dn o r := by
  obtain ⟨z, bz, hz, hbz, hr⟩ := h
  exact hB.from hz r (hB.here z bz hbz r hr)

/-- **(SEP)**: no register live at a block is a parameter of a block at or below it. -/
def SepL (G : BG) : Prop := ∀ o r, Live G o r → ¬ PBel G o r

theorem viewScopeP_of_live {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s)
    (hSep : SepL (viewE nex.laz.ents s)) : ViewScopeP (preViewN nex s) nex := by
  refine ⟨Live (viewE nex.laz.ents s), PBel (viewE nex.laz.ents s), ?_, ?_, hSep, hL⟩
  · rw [noZero_preViewN]; exact Live.scope _
  · rw [noZero_preViewN]; exact PBel.parBelow _

/-- **THE END DERIVATION, mono `|`, from the clauses without a certificate** (the field `view` of `PreOptNRest`):
(LIVE-END), (SEP), (ONCE-ALL) of the view with soft labels, and the posts `Post.th_args`, `TermOK`,
`Post.th_blk`. -/
theorem preViewN_gInvL {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hSep : SepL (viewE nex.laz.ents s))
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true) :
    GInv (fun _ => False) (preViewN nex s) 0 :=
  preViewN_gInvT (viewScopeP_of_live hL hSep) hU hth hT hb

/-- **THE END DERIVATION, mono `&`, from the clauses without a certificate** (the field `view` of `PreOptRest`):
the same clauses, on the view with soft labels, where the state has no soft label and no open soft call (the
existing `runModel_true_sofp` of `lemmas/Total/PreOptN.lean`). -/
theorem preView_gInvL {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hSep : SepL (viewE nex.laz.ents s))
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hs : ∀ o, HoonMap.get s.sofp o = none) (hq : s.soft = HoonMap.empty) :
    GInv (fun _ => False) (preView nex s) 0 := by
  rw [← preViewN_noSoft hs hq]
  exact preViewN_gInvL hL hSep hU hth hT hb

/-- **THE END DERIVATION OF `psrc`, from the clauses without a certificate** (the field `psrc` of `PreOptNRest`):
(LIVE-END), (SEP), (ONCE-ALL), (REQ-PAR), and the posts `Post.th_args`, `TermOK`, `Post.th_blk`, and "the head of an
open soft call is not the label 0" (`CallShape.pos`). -/
theorem preViewN_psrcL {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hSep : SepL (viewE nex.laz.ents s))
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hk0 : ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ 0)
    (hQ : ∀ k b0, HoonMap.get s.g.blocks k = some b0 → ∀ op ∈ reqOps s.soft k,
      ∀ r ∈ aliasReads (renPole (unproxy s.g.cond) op), r ∉ b0.par.map (unproxy s.g.cond)) :
    ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
      GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par :=
  preViewN_psrcT (viewScopeP_of_live hL hSep) hU hth hT hb hk0 hQ

/-! ## The step form of (LIVE-END), and the kit: steps of the code on `Live` -/

/-! ### `+emit`: a block at a new label -/

/-! ### `+emit`, general: `LiveRel.emitOf`, and the side condition on the entries in flight -/

/-! ### The field, as text; the frame of a call and (SEP), as statements (rows only, no proof here) -/

/-- **(RAW-ONCE), the state clause of (ONCE-ALL)**, over the raw blocks: a register has one defining place (a
parameter of a block or an op of a block) among all the blocks of the state. -/
def RawOnce (s : GenSf TM) : Prop := OnceAll (HoonMap.get s.g.blocks)

/-- (LIVE-OLD): what is live behind at an old block and was not live before is a new register. -/
def LiveOld (Ga Gb : BG) (bo re : Nat) : Prop := ∀ o, o < bo → ∀ r, Live Gb o r → Live Ga o r ∨ re ≤ r

/-- (LIVE-SAME): an old block that reaches no touched label (`T`: the goal's target, the blocks of its entries,
and for an entry at a soft label the block of the bond and the head of its call) has the same live registers. -/
def LiveSame (Ga Gb : BG) (bo : Nat) (T : Nat → Prop) : Prop :=
  ∀ o, o < bo → (∀ t, T t → ¬ GFrom Ga o t) → ∀ r, Live Gb o r ↔ Live Ga o r

/-- (PB-OLD): a parameter below an old block behind, not below it before, is a new register or a register of the
goal's need (`gr`). -/
def PBelOld (Ga Gb : BG) (bo re : Nat) (gr : List Nat) : Prop :=
  ∀ o, o < bo → ∀ r, PBel Gb o r → PBel Ga o r ∨ re ≤ r ∨ r ∈ gr

/-- (PB-SAME): an old block that reaches no touched label has the same parameters below. -/
def PBelSame (Ga Gb : BG) (bo : Nat) (T : Nat → Prop) : Prop :=
  ∀ o, o < bo → (∀ t, T t → ¬ GFrom Ga o t) → ∀ r, PBel Gb o r ↔ PBel Ga o r

/-- (SEP), the step form: a call keeps (SEP). -/
def SepStep (Ga Gb : BG) : Prop := SepL Ga → SepL Gb

/-! ### (RAW-ONCE), the state clause of (ONCE-ALL): its kit at `+emit` -/

theorem filterMap_nodup_idx {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {i i' : Nat} {a a' : α} {r : β}, (l.filterMap f).Nodup → l[i]? = some a → l[i']? = some a' →
      f a = some r → f a' = some r → i = i'
  | [], i, i', a, a', r, _, h, _, _, _ => by simp at h
  | x :: l, i, i', a, a', r, hn, h, h', hf, hf' => by
    have hn' : (l.filterMap f).Nodup := by
      cases hx : f x with
      | none => rw [List.filterMap_cons_none hx] at hn; exact hn
      | some y => rw [List.filterMap_cons_some hx] at hn; exact (List.nodup_cons.1 hn).2
    cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ i' =>
        exfalso
        simp at h h'
        subst h
        rw [List.filterMap_cons_some hf] at hn
        exact (List.nodup_cons.1 hn).1 (List.mem_filterMap.2 ⟨a', List.mem_of_getElem? h', hf'⟩)
    | succ i =>
      cases i' with
      | zero =>
        exfalso
        simp at h h'
        subst h'
        rw [List.filterMap_cons_some hf'] at hn
        exact (List.nodup_cons.1 hn).1 (List.mem_filterMap.2 ⟨a, List.mem_of_getElem? h, hf⟩)
      | succ i' =>
        simp at h h'
        exact congrArg Nat.succ (filterMap_nodup_idx hn' h h' hf hf')

/-- **(RAW-ONCE) at `+emit`**: the definitions of the new block are distinct, and no block of the state defines
one. -/
theorem RawOnce.atEmit {s : GenSf TM} {b : Blob} (h : RawOnce s) (hnd : (blockDefs b).Nodup)
    (hfresh : ∀ r ∈ blockDefs b, ∀ p, ¬ GDefSite (HoonMap.get s.g.blocks) r p) : RawOnce (emitS s b) := by
  have hg : ∀ k, HoonMap.get (emitS s b).g.blocks k = if k = s.g.bo then some b else HoonMap.get s.g.blocks k :=
    fun k => by
      show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) k = _
      rw [HoonMap.get_put]
  have old : ∀ r o x, o ≠ s.g.bo → GDefSite (HoonMap.get (emitS s b).g.blocks) r (o, x) →
      GDefSite (HoonMap.get s.g.blocks) r (o, x) := by
    intro r o x ho hp
    cases x with
    | none =>
      obtain ⟨b1, hb1, hr1⟩ := hp
      rw [hg, if_neg ho] at hb1
      exact ⟨b1, hb1, hr1⟩
    | some i =>
      obtain ⟨b1, op, hb1, hi, hd⟩ := hp
      rw [hg, if_neg ho] at hb1
      exact ⟨b1, op, hb1, hi, hd⟩
  have newN : ∀ r, GDefSite (HoonMap.get (emitS s b).g.blocks) r (s.g.bo, none) → r ∈ b.par := by
    intro r hp
    obtain ⟨b1, hb1, hr1⟩ := hp
    rw [hg, if_pos rfl] at hb1
    cases hb1; exact hr1
  have newS : ∀ r i, GDefSite (HoonMap.get (emitS s b).g.blocks) r (s.g.bo, some i) →
      ∃ op, b.body[i]? = some op ∧ aliasDst op = some r := by
    intro r i hp
    obtain ⟨b1, op, hb1, hi, hd⟩ := hp
    rw [hg, if_pos rfl] at hb1
    cases hb1; exact ⟨op, hi, hd⟩
  have newD : ∀ r x, GDefSite (HoonMap.get (emitS s b).g.blocks) r (s.g.bo, x) → r ∈ blockDefs b := by
    intro r x hp
    cases x with
    | none => exact List.mem_append_left _ (newN r hp)
    | some i =>
      obtain ⟨op, hi, hd⟩ := newS r i hp
      exact List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hi, hd⟩)
  have hd := List.nodup_append.1 (show (b.par ++ b.body.filterMap aliasDst).Nodup from hnd)
  intro r p p' hp hp'
  obtain ⟨o, x⟩ := p
  obtain ⟨o', x'⟩ := p'
  by_cases ho : o = s.g.bo
  · by_cases ho' : o' = s.g.bo
    · subst ho
      subst ho'
      cases x with
      | none =>
        cases x' with
        | none => rfl
        | some i' =>
          obtain ⟨op, hi, hdst⟩ := newS r i' hp'
          exact absurd rfl (hd.2.2 r (newN r hp) r (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hi, hdst⟩))
      | some i =>
        cases x' with
        | none =>
          obtain ⟨op, hi, hdst⟩ := newS r i hp
          exact absurd rfl (hd.2.2 r (newN r hp') r (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hi, hdst⟩))
        | some i' =>
          obtain ⟨op, hi, hdst⟩ := newS r i hp
          obtain ⟨op', hi', hdst'⟩ := newS r i' hp'
          rw [filterMap_nodup_idx hd.2.1 hi hi' hdst hdst']
    · rw [ho] at hp
      exact absurd (old r o' x' ho' hp') (hfresh r (newD r x hp) _)
  · by_cases ho' : o' = s.g.bo
    · rw [ho'] at hp'
      exact absurd (old r o x ho hp) (hfresh r (newD r x' hp') _)
    · exact h r _ _ (old r o x ho hp) (old r o' x' ho' hp')

/-- (RAW-ONCE) of a step that writes no block. -/
theorem RawOnce.same {sa sb : GenSf TM} (h : RawOnce sa) (e : sb.g.blocks = sa.g.blocks) : RawOnce sb := by
  unfold RawOnce at h ⊢
  rw [e]; exact h

/-- **THE EXAMPLE SITE** (`[%4 p]` toward a goal with a need, `four_next` of `lemmas/RunS/RunOpsNext.lean`: the
block `[~ [%inc arg pro]~ %hop t]` at the new label, `arg` the new register): (LIVE-REL) of the step from `s1` to
`emitS (reS s1) ..`, toward the goal `[%next [%this pro] t]`, handing back `[[%this arg] bo]`: what is live at the
new block is `arg`, or was live at `t` and is not `pro`. -/
theorem liveRel_inc {ents : List (LazyEnt LS)} {s1 : GenSf TM} {pro t : Nat}
    (hlab : ∀ o b0, HoonMap.get s1.g.blocks o = some b0 → o < s1.g.bo ∧ ∀ t ∈ finTargets b0.fin, t < s1.g.bo)
    (h0 : s1.g.bo ≠ 0) (hown : entOwn ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s1 s1.g.bo = [])
    (hsoft : entSoft ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s1 s1.g.bo = []) (hreq : reqOps s1.soft s1.g.bo = [])
    (ht : t < s1.g.bo) (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    (hrc : HoonMap.get s1.g.cond s1.g.re = none) :
    LiveRel (viewE ents s1)
      (viewE ents (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩)) [t] [pro]
      [s1.g.bo] [s1.g.re] := by
  intro h' hh' r hr
  have e : h' = s1.g.bo := List.mem_singleton.1 hh'
  subst e
  have hup : unproxy (reS s1).g.cond pro = pro := by
    show unproxy s1.g.cond pro = pro
    simp [unproxy, hpc]
  have hur : unproxy (reS s1).g.cond s1.g.re = s1.g.re := by
    show unproxy s1.g.cond s1.g.re = s1.g.re
    simp [unproxy, hrc]
  have hne : s1.g.re ≠ pro := by omega
  have hbl : renBlob (unproxy (reS s1).g.cond) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩ =
      ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩ := by
    simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map_cons, List.map_nil, hup, hur]
  have hL := Live.emitS_new (ents := ents) (s := reS s1) (b := ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩)
      hlab h0 hown hsoft hreq (by intro x hx; simp [finTargets, jmp0] at hx; rw [hx]; exact ht) hr
  rw [hbl] at hL
  rcases hL with ⟨i, hi, -, -⟩ | ⟨j, hj, hl, hd⟩
  · left
    rcases hi with h | ⟨-, h⟩
    · rcases i with _ | i
      · simp [aliasReads, aliasDst, Opt.poleRegs, List.erase_cons, hne] at h
        exact List.mem_singleton.2 h
      · simp at h
    · simp [finRegs, Opt.jmpRegs, jmp0] at h
  · right
    have hj' : j.there = t := by
      simpa [getJmps, jmp0] using congrArg Jmp.there (List.mem_singleton.1 hj)
    refine ⟨fun hm => hd ?_, t, List.mem_singleton.2 rfl, hj' ▸ hl⟩
    have e : r = pro := List.mem_singleton.1 hm
    simp [blockDefs, aliasDst, e]

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.gInv_of_scope
#print axioms Formalization.SkaModel.Total.Scope.addEntry
#print axioms Formalization.SkaModel.Total.preViewN_gInv_down
#print axioms Formalization.SkaModel.Total.preView_gInv
#print axioms Formalization.SkaModel.Total.downG_of_scope
#print axioms Formalization.SkaModel.Total.view_gInv
#print axioms Formalization.SkaModel.Total.preViewN_gInvP
#print axioms Formalization.SkaModel.Total.preView_gInvP
#print axioms Formalization.SkaModel.Total.preViewN_psrc
#print axioms Formalization.SkaModel.Total.view_term
#print axioms Formalization.SkaModel.Total.preViewN_gInvT
#print axioms Formalization.SkaModel.Total.preView_gInvT
#print axioms Formalization.SkaModel.Total.preViewN_psrcT
#print axioms Formalization.SkaModel.Total.preViewN_gInvL
#print axioms Formalization.SkaModel.Total.preView_gInvL
#print axioms Formalization.SkaModel.Total.preViewN_psrcL
#print axioms Formalization.SkaModel.Total.RawOnce.atEmit
#print axioms Formalization.SkaModel.Total.liveRel_inc
