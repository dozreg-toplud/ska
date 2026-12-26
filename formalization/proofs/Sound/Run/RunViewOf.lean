import proofs.Total.PreOptN
import proofs.Total.PreGraph
import proofs.Sound.Run.RunVwBasic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view of the walk from a scope: the end derivation

The fields `view` of `PreOptRest` / `PreOptNRest` (`proofs/Total/WalkGivesOptimizerInput.lean`) ask the four path clauses
`GInv (fun _ => False) G 0` of the view `G = preView nex s` / `preViewN nex s` of what the walk hands back.  This
file derives them from clauses that speak of no path:

* **`Scope G Av`** (SCOPE): `Av o r` reads "the register `r` must be defined above the block `o`" ("owed" below).  Two local
  clauses: `edge` (what is owed to the target of a jump is owed to the jumping block or defined in it) and `read`
  (a register read at a place of a block is owed to the block, is a parameter of it, or is the destination of an op
  in front of the place).  It is a post-fixpoint of the liveness equations, so the least `Av` is "live at the entry
  of `o`"; no path is named.
* **`OnceAll G`** (ONCE-ALL): a register has one defining place among ALL the blocks of `G`, reached or not.
* **`DownG G`**: `GInv.down` for the reads of the blocks: no block at or below the place of a read has the register as
  a parameter.

`gInv_of_scope`: a scope that owes nothing to the entry, (ONCE-ALL) and `down` give `GInv In G e` for every `In`.
The path reasoning of the fields is all here (`Scope.above`: on a path from the entry, a register owed to the last
block is defined by a block earlier on the path).

`Scope.addEntry`: block 0 of the view (it fills the sure need and hops to the jump handed
back) on top of the clauses of the other blocks, when the scope owes to the target of the jump handed back only
registers of the sure need and the jump passes no argument (`Post.th_args`).

The fields `view` and `psrc` of the input of the optimizer are derived in `RunViewOfEnd.lean` (`preViewN_gInvR`,
`preView_gInvR`) and `RunViewOfArg.lean` (`preViewN_gInvA`, `preView_gInvA`, `preViewN_psrcA`).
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
open Formalization.SkaModel.Opt (ReadAt)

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

theorem preViewN_zero (nex : NextL LS) (s : GenSf TM) :
    preViewN nex s 0 = some ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩ := ite_eq_left rfl

/-! ## `down` and `psrc`: parameters at or below a block -/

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
  rw [ite_eq_right hj0]
  by_cases ho : o = 0
  · subst ho
    rw [h0] at hob
    cases hob
    have hj' : j = th := by simpa [getJmps] using hj
    subst hj'
    rw [ite_eq_left rfl]; omega
  · rw [ite_eq_right ho]
    obtain ⟨b0, hb0, hjj⟩ := hG o b ho hob
    exact hr o b0 hb0 _ (hjj j hj)

/-! ## The step form of (LIVE-END), and its lemmas: steps of the code on `Live` -/

/-! ### The field, as text; the frame of a call and (SEP), as statements -/

/-- **(RAW-ONCE), the state clause of (ONCE-ALL)**, over the raw blocks: a register has one defining place (a
parameter of a block or an op of a block) among all the blocks of the state. -/
def RawOnce (s : GenSf TM) : Prop := OnceAll (HoonMap.get s.g.blocks)

/-! ### (RAW-ONCE), the state clause of (ONCE-ALL): its lemmas at `+emit` -/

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

end Formalization.SkaModel.Total
