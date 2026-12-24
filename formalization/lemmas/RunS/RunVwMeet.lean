import lemmas.RunS.RunVwFold
import lemmas.RunS.RunFrontVSite
import lemmas.RunS.RunFrontVColl
import lemmas.RunS.RunMeetLax

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The view law of `+meet` (track VL, run two, 2026-12-24)

`+meet` (Hoon 4975; `meet`, `lemmas/Run/Model/Ska/CompLazyRun.lean` 303, with `wholeInto` 341 and `meetLax` 364)
meets, in the block `o` of an entry of a lazy need, the need `t` of the entry out of the registers of a need `l`
of the same noun.  It is the gate of the walk of `+lerf` at an entry at a block (`lerfGate` 394).

## The statement

`MeetVw run o l t`: for every run of `run` from `g` to `g'` under `MPre o g l t` (the precondition of the law
`MeetLaw`, `RunMeet.lean` 52), every target `tgt` and every list `gS` of sure registers that holds the registers
of `l` and none of `t`, and every entry `e` at `o` with the need `t`:

  `VwG ⟨g, so, sp⟩ ⟨g', so, sp⟩ [e] tgt gS [] tgt gS`

the three view clauses from the side "the entry `e`, the sure registers `gS`" to the side "no entry, the sure
registers `gS`".  The registers of `l` stand as SURE registers on both sides (the per-entry clause fixed by
track W for both kinds of entry of the walk of `+lerf`; with `[]` sure registers the clause is false, since
behind the step the registers of `l` that the new ops read are live at `tgt`).  `gS` is any list that holds the
registers of `l`, because the halves of a pair are met one after the other with the same side.

Beside `MPre` the statement asks the facts `MSide s tgt gS` of the state before (each kept by every step of
`+meet`, `MSide.step`): `StOK`; no block jumps to `tgt`, and `tgt` is an old label and no block of a bond; the
registers of `gS` are old; (NO-DEF) no block and no record of an open call defines a register of `gS`, read
through the proxies.  And of the block: `o` is no soft label, is `Bare`, and is not the label 0 (the view hides the label 0, and a cut moves the body of `o` to a label that the view shows: finding of track V at `cut_vw`).  At the site (`lerf_at`) `gS` is exactly
`flattenNeed l`, new registers of `+need-ord-alloc-regs`, so (NO-DEF) is free there.

## The written attempt to refute the statement by a hand-built value (sent to the coordinator 2026-12-24 01:12,
accepted 01:20)

(LIVE) The new code reads proxies of registers of `l` (read through the proxies: registers of `gS`), the flag of
a `%lax` of `l` at the test block of a cut (same), and registers that the new code defines in front of the read
(the cuts of `+kern-need`; `h`, `t` of `[%con h t d]`, which the later `+whole-into` defines in FRONT of the
`%con`; at a cut the body moves behind the join, whose parameters are the registers of `t`).  What the fills of
`t` killed stays killed: every way through the new code defines every register of `t`.  Tried: a register of `t`
twice (excluded, `MPre.nodup`), a register of `l` in `t` (excluded, `MPre.apart`), `tgt = o` (holds), a rider
entry at `o` itself (holds: its fills stay at the label `o`).
(ARG-ND) New jumps: the two branch blocks of a cut pass the COPIES of `+fork-need` to the join; the copies are
new registers, and the inner `+meet` defines them in the branch blocks, above the join.  Old jumps pass old
registers; the registers newly defined are new, or registers of `t`, defined at `o` before (the fill) and at a
block reached only through `o` behind.
(ARG-NS), (SRC-NS) The new blocks are reached only through `o` and left only by what `o` ended with, so "reaches
`tgt`" behind implies it before; no record is new.
(SRC-ND), (SRC-AP), (REQ-NP) No record is filed; sources are old registers and keep their proxies.
THE ONE VALUE THAT BREAKS IT: `o` the HEAD block of an open soft call at a cut (the request ops of the view stay
at the label `o` while the body moves).  Excluded by the model: `meetLax` starts with `copyTag o ..`, which is
`none` at a block without a tag, and a head has no tag; in the statement by `Bare`.

## The proof

By the induction of `meet_all` (`RunMeetLax.lean` 1533).  A step that puts ops in front of the block `o` is one
call of a consumer: `front1_vw` (the first consumer `VwG.ofFront`, `RunVwGate.lean`: new proxies, no entry handed
back) or `front2_vw` (V's `Turn.ofOps` on the second consumer: no proxy, the ops may read entries handed back at
the block).  The steps of one case are put in a row by `VwG.then`, the entries not yet met riding (`VwG.frame`).
The cut of `+meet-lax` is `cut_vw` (track V, `RunVwCut.lean`), read as a hypothesis until that file exists.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. The side facts and the statement -/

/-- **The facts of the state that the view law of `+meet` asks beside `MPre`**, for the target `tgt` and the sure
registers `gS`: see the text at the top of the file. -/
structure MSide (s : GenSf TM) (tgt : Nat) (gS : List Nat) : Prop where
  ok : StOK s
  tlt : tgt < s.g.bo
  tnj : NoJB s.g.blocks tgt
  tso : HoonMap.get s.soft tgt = none
  glt : ∀ r ∈ gS, r < s.g.re
  gnd : ∀ r ∈ gS, NoDB s.g r
  gnr : ∀ r ∈ gS, ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
    unproxy s.g.cond z ≠ r

/-- **The side facts across a step of the law at the block `o`** that defines no register of `gS`. -/
theorem MSide.step {g g' : Gen TM} {so : TM SoftCall} {sp : TM SoftPart} {o tgt : Nat} {gS : List Nat}
    {Tg : List Nat → Prop} {R : Nat → Prop} (M : MSide ⟨g, so, sp⟩ tgt gS) (S : Step g g' (· = o) Tg)
    (hbare : Bare ⟨g, so, sp⟩ o) (D : DefsG g g' R) (hR : ∀ r ∈ gS, ¬ R r) : MSide ⟨g', so, sp⟩ tgt gS :=
  ⟨S.okS ⟨g, so, sp⟩ rfl M.ok (fun x _ hx => by rw [hx]; exact hbare),
    Nat.lt_of_lt_of_le M.tlt S.bo_le, S.jmp tgt M.tlt M.tnj, M.tso,
    fun r hr => Nat.lt_of_lt_of_le (M.glt r hr) S.re_le,
    fun r hr => D r (M.glt r hr) (hR r hr) (M.gnd r hr),
    fun r hr c e hc q hq z hz => by
      have hz' : z < g.re := (M.ok.soft.req c e hc q hq).2 z hz
      show unproxy g'.cond z ≠ r
      rw [unproxy_congr (S.cond_old z hz')]
      exact M.gnr r hr c e hc q hq z hz⟩

/-- **The view law of one arm of `+meet`** at the block `o`, from the need `l` to the need `t`: see the text at
the top of the file. -/
def MeetVw (run : CM TM Unit) (o : Nat) (l t : Need) : Prop :=
  ∀ (g g' : Gen TM) (so : TM SoftCall) (sp : TM SoftPart), run g = some ((), g') → MPre o g l t →
    ∀ (tgt : Nat) (gS : List Nat) (e : LazyEnt LS), MSide ⟨g, so, sp⟩ tgt gS →
      HoonMap.get sp o = none → Bare ⟨g, so, sp⟩ o → o ≠ 0 →
      (∀ r ∈ flattenNeed l, r ∈ gS) → (∀ r ∈ flattenNeed t, r ∉ gS) → e.o = o → e.sure.ned = t →
      VwG ⟨g, so, sp⟩ ⟨g', so, sp⟩ [e] tgt gS [] tgt gS

/-! ## 2. The two fronts -/

/-- **A front at the block `o` that meets the entry `e` out of the sure registers `gS`, with new proxies** (the
first consumer): the state behind has the ops `K` in front of the block `o`, the old registers keep their
proxies, the ops read registers of `gS` through the proxies or what they define, define every register of the
entry, and define new registers or registers of the entry, none a proxy. -/
theorem front1_vw {s : GenSf TM} {g' : Gen TM} {o tgt : Nat} {gS : List Nat} {e : LazyEnt LS} {K : List Pole}
    (M : MSide s tgt gS) (hpl : HoonMap.get s.sofp o = none)
    (hb : ∀ x, HoonMap.get g'.blocks x =
      (HoonMap.get s.g.blocks x).map fun b => (⟨b.par, at1 o K x ++ b.body, b.fin⟩ : Blob))
    (hre : s.g.re ≤ g'.re)
    (hco : ∀ k, k < s.g.re → HoonMap.get g'.cond k = HoonMap.get s.g.cond k)
    (hKr : ∀ p ∈ K, ∀ r ∈ Opt.poleRegs p, r < g'.re)
    (hKn : ∀ d ∈ K.filterMap aliasDst, HoonMap.get g'.cond d = none)
    (hrd : RdOps (· ∈ gS) (K.map (renPole (unproxy g'.cond))))
    (hcov : ∀ ρ ∈ flattenNeed e.sure.ned, ρ ∈ K.filterMap aliasDst)
    (hdst : ∀ d ∈ K.filterMap aliasDst, s.g.re ≤ d ∨ d ∈ flattenNeed e.sure.ned)
    (heo : e.o = o) (hE : ∀ r ∈ flattenNeed e.sure.ned, r ∉ gS) :
    VwG s ⟨g', s.soft, s.sofp⟩ [e] tgt gS [] tgt gS := by
  have hok := M.ok
  have hat : at1 o K o = K := by unfold at1; rw [if_pos rfl]
  have hnat : ∀ x, x ≠ o → at1 o K x = [] := fun x hx => by unfold at1; rw [if_neg hx]
  have eK : ∀ x b K', HoonMap.get s.g.blocks x = some b →
      HoonMap.get g'.blocks x = some ⟨b.par, K' ++ b.body, b.fin⟩ → K' = at1 o K x := fun x b K' h0 h1 =>
    front_inj h1 (by rw [hb x, h0]; rfl)
  have nR : ∀ c (e0 : SoftCall) R, HoonMap.get s.soft c = some e0 →
      HoonMap.get s.soft c = some { e0 with req := R ++ e0.req } → R = [] := fun c e0 R h0 h1 =>
    recs_inj h1 (show HoonMap.get s.soft c = some { e0 with req := [] ++ e0.req } from h0)
  have dK : ∀ x, ∀ d ∈ (at1 o K x).filterMap aliasDst, x = o ∧ d ∈ K.filterMap aliasDst := fun x d hd => by
    by_cases hx : x = o
    · rw [hx, hat] at hd; exact ⟨hx, hd⟩
    · rw [hnat x hx] at hd; cases hd
  have fv0 : FrontV (· ∈ gS)
      (fun x ρ => (x = tgt ∧ ρ ∈ gS) ∨ ∃ e' ∈ [e], e'.o = x ∧ ρ ∈ flattenNeed e'.sure.ned)
      (fun _ _ => False) s ⟨g', s.soft, s.sofp⟩ :=
    FrontV.ofBlocks (K := at1 o K) hb rfl
      (fun x => by
        by_cases hx : x = o
        · rw [hx, hat]; exact hrd
        · rw [hnat x hx]; exact RdOps.nil _)
      (fun x ρ hC => by
        rcases hC with ⟨_, h⟩ | ⟨e', he', hx, hρ⟩
        · exact Or.inl h
        · rw [List.mem_singleton.1 he'] at hx hρ
          rw [← hx, heo, hat]
          exact Or.inr (hcov ρ hρ))
  have fv : FrontV (· ∈ gS)
      (fun x ρ => (x = tgt ∧ ρ ∈ gS) ∨ ∃ e' ∈ [e], e'.o = x ∧ ρ ∈ flattenNeed e'.sure.ned)
      (fun c ρ => ∃ e' ∈ [e], ∃ p, HoonMap.get s.sofp e'.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e'.sure.ned)
      s ⟨g', s.soft, s.sofp⟩ :=
    fv0.mono (fun _ _ h => h) (fun c ρ hD => by
      obtain ⟨e', he', p, hp, _⟩ := hD
      rw [List.mem_singleton.1 he', heo, hpl] at hp
      cases hp)
  have fa : FrontAt
      (fun x ρ => (x = tgt ∧ ρ ∈ gS) ∨ ∃ e' ∈ [e], e'.o = x ∧ ρ ∈ flattenNeed e'.sure.ned)
      (fun c ρ => ∃ e' ∈ [e], ∃ p, HoonMap.get s.sofp e'.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e'.sure.ned)
      s ⟨g', s.soft, s.sofp⟩ :=
    ⟨fun x b K' h0 h1 d hd => by
        rw [eK x b K' h0 h1] at hd
        obtain ⟨hx, hd⟩ := dK x d hd
        exact (hdst d hd).imp id (fun h => Or.inr ⟨e, List.mem_singleton.2 rfl, heo.trans hx.symm, h⟩),
      fun c e0 R h0 h1 y hy => by rw [nR c e0 R h0 h1] at hy; cases hy⟩
  have fw : FrontW (· ∈ gS)
      (fun x ρ => (x = tgt ∧ ρ ∈ gS) ∨ ∃ e' ∈ [e], e'.o = x ∧ ρ ∈ flattenNeed e'.sure.ned)
      (fun c ρ => ∃ e' ∈ [e], ∃ p, HoonMap.get s.sofp e'.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e'.sure.ned)
      s ⟨g', s.soft, s.sofp⟩ :=
    ⟨fv, fa, hre, hco,
      (fun x b K' h0 h1 p hp r hr => by
        rw [eK x b K' h0 h1] at hp
        by_cases hx : x = o
        · rw [hx, hat] at hp; exact hKr p hp r hr
        · rw [hnat x hx] at hp; cases hp),
      (fun x b K' h0 h1 d hd => by
        rw [eK x b K' h0 h1] at hd
        exact hKn d (dK x d hd).2),
      (fun c e0 R h0 h1 y hy => by rw [nR c e0 R h0 h1] at hy; cases hy),
      (fun c e0 R h0 h1 y hy => by rw [nR c e0 R h0 h1] at hy; cases hy),
      fun c h => h⟩
  have hnj' : ∀ y b0, HoonMap.get g'.blocks y = some b0 → tgt ∉ finTargets b0.fin :=
    noJmp_prepV (s := s) (s' := ⟨g', s.soft, s.sofp⟩) (K := at1 o K) hb M.tnj
  exact VwG.ofFront fw.toV fw.toAt fw.hsn (fw.hu hok) fw.hnpK fw.hnpR
    (fun k b hb0 => by
      cases hp : HoonMap.get s.sofp k with
      | none => rfl
      | some p => rw [(hok.soft.lab k p hp).2] at hb0; cases hb0)
    (fun x b K' h0 h1 d hd hm => by
      rw [eK x b K' h0 h1] at hd
      rcases hdst d (dK x d hd).2 with h | h
      · have := M.glt d hm; omega
      · exact hE d h hm)
    (fun c e0 R h0 h1 y hy => by rw [nR c e0 R h0 h1] at hy; cases hy)
    (fw.hhome (fun l => Or.inl rfl)) (hargs_ok hok) (fun r hr => Or.inr hr)
    (fun c e0 y hc hy => fw.old (hok.soft.req c e0 hc y hy).1)
    (fun c e0 y hc hy => unproxy_lt hok (hok.soft.req c e0 hc y hy).1)
    (fun F _ c e0 y _ _ h1 h2 => absurd h1 h2)
    (fun F _ hFr r hr c _ hd => by
      obtain ⟨z, bz, _, hz, hd⟩ := hd
      exact viewE_defs_noDef (M.gnd r hr) (M.gnr r hr)
        (fun e' he' hm => by
          rcases List.mem_append.1 he' with h | h
          · rw [List.mem_singleton.1 h] at hm; exact hE r hm hr
          · exact (hFr e' h r hm).2 (mem_sideRegs.2 (Or.inl hr))) hz hd)
    (fun F _ c e0 R y hc hc' hy _ => by rw [nR c e0 R hc hc'] at hy; cases hy)
    (fun F X _ _ _ => SrcNS.of_noJmp (s := ⟨g', s.soft, s.sofp⟩) hnj' M.tso _)
    (fw.reqNP hok)

/-- **A front at the block of the entry `e` without proxies, which hands back the entries `Eb` at the block**
(the second consumer, by V's `Turn.ofOps`), the sure registers `gS` riding. -/
theorem front2_vw {s : GenSf TM} {gb : Gen TM} {tgt : Nat} {gS : List Nat} {e : LazyEnt LS}
    {Eb : List (LazyEnt LS)} {nw : List Nat} {K : List Pole} (M : MSide s tgt gS)
    (hok' : StOK ⟨gb, s.soft, s.sofp⟩) (P : Prep (at1 e.o K) s.g gb)
    (V : OpsV s.g.re (flattenNeed e.sure.ned) nw K)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hns : HoonMap.get s.sofp e.o = none) (heo : e.o < s.g.bo) (hEb : ∀ q ∈ Eb, q.o = e.o)
    (hEr : ∀ ρ, ρ ∈ nw ↔ ∃ q ∈ Eb, ρ ∈ flattenNeed q.sure.ned) (hlt : ∀ ρ ∈ nw, ρ < gb.re)
    (hE : ∀ r ∈ flattenNeed e.sure.ned, r ∉ gS) :
    VwG s ⟨gb, s.soft, s.sofp⟩ [e] tgt gS Eb tgt gS := by
  have A := ((Turn.ofOps tgt M.ok hok' P V hnc hns heo hEb hEr hlt).vw M.tnj M.tso).frame [] gS
    (fun q hq => by cases hq) (fun q _ _ q' hq' => by cases hq') (fun q hq => by cases hq)
    (fun r hr => ⟨M.glt r hr, fun hm => by
      rcases mem_sideRegs.1 hm with h | ⟨e0, he0, h⟩
      · cases h
      · rw [List.mem_singleton.1 he0] at h
        exact hE r h hr⟩)
    (fun F _ q hq => by cases hq)
  simp only [List.append_nil, List.nil_append] at A
  exact A

/-- No ops in front. -/
theorem prep_nilAt (g : Gen TM) (o : Nat) : Prep (at1 o []) g g :=
  ⟨fun x => by
      have e : at1 o ([] : List Pole) x = [] := by unfold at1; split <;> rfl
      rw [e]
      cases HoonMap.get g.blocks x <;> rfl,
    rfl, Nat.le_refl _⟩

/-- **The entry `e` at a block read as the entries `Eb` at the block on the same registers**: no step. -/
theorem regroup_vw {s : GenSf TM} {tgt : Nat} {gS : List Nat} {e : LazyEnt LS} {Eb : List (LazyEnt LS)}
    (M : MSide s tgt gS) (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hns : HoonMap.get s.sofp e.o = none) (heo : e.o < s.g.bo) (hEb : ∀ q ∈ Eb, q.o = e.o)
    (hEr : ∀ ρ, ρ ∈ flattenNeed e.sure.ned ↔ ∃ q ∈ Eb, ρ ∈ flattenNeed q.sure.ned)
    (hlt : ∀ ρ ∈ flattenNeed e.sure.ned, ρ < s.g.re) (hE : ∀ r ∈ flattenNeed e.sure.ned, r ∉ gS) :
    VwG s s [e] tgt gS Eb tgt gS :=
  front2_vw (gb := s.g) (nw := flattenNeed e.sure.ned) (K := []) M M.ok (prep_nilAt s.g e.o)
    ⟨RdOps.nil _, fun ρ h => Or.inl h, (fun p hp => by cases hp), fun ρ h => Or.inl h⟩ hnc hns heo hEb hEr hlt hE

/-! ## 3. The cases without a flag -/

/-- **Nothing asked** (`t = %none`): no step, and the entry has no register. -/
theorem vw_none (o : Nat) (l : Need) : MeetVw (pure ()) o l Need.none := by
  intro g g' so sp h pre tgt gS e M hpl hbare ho0 hgl hgt heo hen
  have h' : some ((), g) = some ((), g') := h
  cases h'
  have hfl : flattenNeed e.sure.ned = [] := by rw [hen]; rfl
  exact regroup_vw M (fun r hr => by rw [hfl] at hr; cases hr) (by rw [heo]; exact hpl)
    (by rw [heo]; exact pre.ho) (fun q hq => by cases hq) (fun ρ => by rw [hfl]; simp)
    (fun ρ hρ => by rw [hfl] at hρ; cases hρ) (fun r hr => by rw [hfl] at hr; cases hr)

/-- **Two arms, one on each half of a pair**, the second after the first, on two entries at the block: the
first arm with the second entry riding, then the second arm. -/
theorem vw_halves {o : Nat} {p q tp tq : Need} {r1 r2 : CM TM Unit} (lp : MeetLaw r1 o p tp)
    (vp : MeetVw r1 o p tp) (vq : MeetVw r2 o q tq) {g g1 g2 : Gen TM} {so : TM SoftCall} {sp : TM SoftPart}
    (h1 : r1 g = some ((), g1)) (h2 : r2 g1 = some ((), g2))
    (hok : GOK g) (ho : o < g.bo) (hl : ∀ x ∈ flattenNeed p ++ flattenNeed q, x < g.re)
    (ht : ∀ x ∈ flattenNeed tp ++ flattenNeed tq, x < g.re ∧ HoonMap.get g.cond x = none)
    (hnd : (flattenNeed tp ++ flattenNeed tq).Nodup)
    (hap : ∀ x ∈ flattenNeed p ++ flattenNeed q, x ∉ flattenNeed tp ++ flattenNeed tq)
    (hlp : laxIn false tp = true) (hlq : laxIn false tq = true)
    (hlc : ∀ x ∈ flattenNeed p ++ flattenNeed q, HoonMap.get g.cond x = none)
    (htn : ∀ x ∈ flattenNeed tp ++ flattenNeed tq, NoDB g x)
    {tgt : Nat} {gS : List Nat} (M : MSide ⟨g, so, sp⟩ tgt gS) (hpl : HoonMap.get sp o = none)
    (hbare : Bare ⟨g, so, sp⟩ o) (ho0 : o ≠ 0) (hgl : ∀ r ∈ flattenNeed p ++ flattenNeed q, r ∈ gS)
    (hgt : ∀ r ∈ flattenNeed tp ++ flattenNeed tq, r ∉ gS) {e1 e2 : LazyEnt LS}
    (ho1 : e1.o = o) (hn1 : e1.sure.ned = tp) (ho2 : e2.o = o) (hn2 : e2.sure.ned = tq) :
    VwG ⟨g, so, sp⟩ ⟨g2, so, sp⟩ [e1, e2] tgt gS [] tgt gS := by
  have hdj := (List.nodup_append.1 hnd).2.2
  have pre1 : MPre o g p tp := ⟨hok, ho, fun x hx => hl x (List.mem_append_left _ hx),
    fun x hx => ht x (List.mem_append_left _ hx), (List.nodup_append.1 hnd).1,
    fun x hx hx' => hap x (List.mem_append_left _ hx) (List.mem_append_left _ hx'), hlp,
    fun x hx => hlc x (List.mem_append_left _ hx), fun x hx => htn x (List.mem_append_left _ hx)⟩
  obtain ⟨s1, _, D1, _⟩ := lp g g1 h1 pre1
  have pre2 : MPre o g1 q tq := ⟨s1.ok hok, Nat.lt_of_lt_of_le ho s1.bo_le,
    fun x hx => Nat.lt_of_lt_of_le (hl x (List.mem_append_right _ hx)) s1.re_le,
    fun x hx => s1.treg (ht x (List.mem_append_right _ hx)), (List.nodup_append.1 hnd).2.1,
    fun x hx hx' => hap x (List.mem_append_right _ hx) (List.mem_append_right _ hx'), hlq,
    fun x hx => (s1.treg ⟨hl x (List.mem_append_right _ hx), hlc x (List.mem_append_right _ hx)⟩).2,
    fun x hx => D1 x (ht x (List.mem_append_right _ hx)).1 (fun h => hdj x h x hx rfl)
      (htn x (List.mem_append_right _ hx))⟩
  have M1 : MSide ⟨g1, so, sp⟩ tgt gS :=
    M.step s1 hbare D1 (fun r hr h => hgt r (List.mem_append_left _ h) hr)
  have hbare1 : Bare ⟨g1, so, sp⟩ o := hbare
  have A := (vp g g1 so sp h1 pre1 tgt gS e1 M hpl hbare ho0 (fun r hr => hgl r (List.mem_append_left _ hr))
      (fun r hr => hgt r (List.mem_append_left _ hr)) ho1 hn1).frame [e2] []
    (fun q' hq' => by
      rw [List.mem_singleton.1 hq']
      show e2.o < g.bo
      rw [ho2]; exact ho)
    (fun q' hq' hs => by
      rw [List.mem_singleton.1 hq'] at hs
      have hs' : (HoonMap.get sp e1.o).isSome = true := hs
      rw [ho1, hpl] at hs'
      exact absurd hs' (by simp))
    (fun q' hq' r hr => by
      rw [List.mem_singleton.1 hq', hn2] at hr
      refine ⟨(ht r (List.mem_append_right _ hr)).1, fun hm => ?_⟩
      rcases mem_sideRegs.1 hm with h | ⟨e0, he0, h⟩
      · exact hgt r (List.mem_append_right _ hr) h
      · rw [List.mem_singleton.1 he0, hn1] at h
        exact hdj r h r hr rfl)
    (fun r hr => by cases hr)
    (fun F _ => EntFar.of_noJmp M1.ok.sofp M1.tnj M1.tso _)
  have B := vq g1 g2 so sp h2 pre2 tgt gS e2 M1 hpl hbare1 ho0 (fun r hr => hgl r (List.mem_append_right _ hr))
    (fun r hr => hgt r (List.mem_append_right _ hr)) ho2 hn2
  simp only [List.append_nil, List.nil_append, List.singleton_append] at A
  exact A.then B s1.bo_le s1.re_le (fun q' hq' => Or.inr ⟨q', List.mem_cons_of_mem _ hq', rfl⟩)
    (fun l _ h => h)
    (fun r hr => Or.inr (by
      rcases mem_sideRegs.1 hr with h | ⟨q', hq', h⟩
      · exact mem_sideRegs.2 (Or.inl h)
      · exact mem_sideRegs.2 (Or.inr ⟨q', List.mem_cons_of_mem _ hq', h⟩)))

/-- **A pair against a pair** (Hoon lines 4996 to 4998): the entry read as two entries at the block, one on
each half. -/
theorem vw_pair_pair {o : Nat} {p q tp tq : Need} {r1 r2 : CM TM Unit} (lp : MeetLaw r1 o p tp)
    (vp : MeetVw r1 o p tp) (vq : MeetVw r2 o q tq) :
    MeetVw (do r1; r2) o (Need.pair p q) (Need.pair tp tq) := by
  intro g g' so sp h pre tgt gS e M hpl hbare ho0 hgl hgt heo hen
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  have hfl : flattenNeed e.sure.ned = flattenNeed tp ++ flattenNeed tq := by rw [hen]; rfl
  have R := regroup_vw (e := e)
    (Eb := [{ e with sure := ⟨tp, e.sure.lok⟩ }, { e with sure := ⟨tq, e.sure.lok⟩ }]) M
    (fun r hr => by rw [hen] at hr; exact (pre.treg r hr).2) (by rw [heo]; exact hpl)
    (by rw [heo]; exact pre.ho)
    (fun q' hq' => by
      rcases List.mem_cons.1 hq' with h | h
      · rw [h]
      · rw [List.mem_singleton.1 h])
    (fun ρ => by
      rw [hfl]
      constructor
      · intro h
        rcases List.mem_append.1 h with h | h
        · exact ⟨_, List.mem_cons_self, h⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · rintro ⟨q', hq', h⟩
        rcases List.mem_cons.1 hq' with h' | h'
        · rw [h'] at h; exact List.mem_append_left _ h
        · rw [List.mem_singleton.1 h'] at h; exact List.mem_append_right _ h)
    (fun ρ hρ => by rw [hen] at hρ; exact (pre.treg ρ hρ).1)
    (fun r hr => by rw [hen] at hr; exact hgt r hr)
  have H := vw_halves lp vp vq (so := so) (sp := sp) h1 h2 pre.ok pre.ho pre.lreg pre.treg pre.nodup pre.apart
    (laxIn_pair pre.lax).1 (laxIn_pair pre.lax).2 pre.lnc pre.tnd M hpl hbare ho0 hgl hgt
    (e1 := { e with sure := ⟨tp, e.sure.lok⟩ }) (e2 := { e with sure := ⟨tq, e.sure.lok⟩ }) heo rfl heo rfl
  exact R.then H (Nat.le_refl _) (Nat.le_refl _)
    (fun q' hq' => Or.inr ⟨e, List.mem_cons_self, by
      rcases List.mem_cons.1 hq' with h | h
      · rw [h]
      · rw [List.mem_singleton.1 h]⟩)
    (fun l _ h => h)
    (fun r hr => Or.inr (by
      rcases mem_sideRegs.1 hr with h | ⟨q', hq', h⟩
      · exact mem_sideRegs.2 (Or.inl h)
      · refine mem_sideRegs.2 (Or.inr ⟨e, List.mem_cons_self, ?_⟩)
        rw [hfl]
        rcases List.mem_cons.1 hq' with h' | h'
        · rw [h'] at h; exact List.mem_append_left _ h
        · rw [List.mem_singleton.1 h'] at h; exact List.mem_append_right _ h))

/-! ## 4. The cases with ops of their own -/

/-- Two steps in a row at one entry: the step to the entries `Eb` at the block of `e`, on registers of `e` or
new ones, then the step that meets `Eb`. -/
theorem then_at {s sA s2 : GenSf TM} {tgt : Nat} {gS : List Nat} {e : LazyEnt LS} {Eb : List (LazyEnt LS)}
    (R : VwG s sA [e] tgt gS Eb tgt gS) (H : VwG sA s2 Eb tgt gS [] tgt gS)
    (hbo : s.g.bo ≤ sA.g.bo) (hre : s.g.re ≤ sA.g.re) (hEb : ∀ q ∈ Eb, q.o = e.o)
    (hwas : ∀ l, l < s.g.bo → (HoonMap.get sA.sofp l).isSome = true → (HoonMap.get s.sofp l).isSome = true)
    (hEr : ∀ q ∈ Eb, ∀ r ∈ flattenNeed q.sure.ned, s.g.re ≤ r ∨ r ∈ flattenNeed e.sure.ned) :
    VwG s s2 [e] tgt gS [] tgt gS :=
  R.then H hbo hre (fun q hq => Or.inr ⟨e, List.mem_cons_self, (hEb q hq).symm⟩) hwas
    (fun r hr => by
      rcases mem_sideRegs.1 hr with h | ⟨q, hq, h⟩
      · exact Or.inr (mem_sideRegs.2 (Or.inl h))
      · exact (hEr q hq r h).imp id (fun h' => mem_sideRegs.2 (Or.inr ⟨e, List.mem_cons_self, h'⟩)))

/-- The reads of a cons. -/
theorem rdCon {h t d ρ : Nat} (hh : h ≠ d) (ht : t ≠ d) (hρ : ρ ∈ aliasReads (Pole.con h t d)) :
    ρ = h ∨ ρ = t := by
  have h1 : ρ ∈ [h, t, d].erase d := hρ
  have e' : [h, t, d].erase d = [h, t] := by simp [hh, ht]
  rw [e'] at h1
  simpa using h1

/-- **A noun whole in one register, met in parts** (Hoon lines 4990 to 4994): a proxy of the register, then the
ops of `+kern-need` from it in front of the block. -/
theorem vw_kern (o r : Nat) (t : Need) :
    MeetVw (do let src ← proxy r o; let ops ← kernNeed src t; addOps o ops) o (Need.this r) t := by
  intro g g' so sp h pre tgt gS e M hpl hbare ho0 hgl hgT heo hen
  have hd := pre.ok.nodrop
  obtain ⟨src, g1, hp, h⟩ := bindC_some h
  obtain ⟨ops, g2, hk, ha⟩ := bindC_some h
  obtain ⟨tag, htag, rfl, rfl⟩ := proxy_inv hp hd
  have hr : r < g.re := pre.lreg r (by simp [flattenNeed])
  have hfixt : ∀ x ∈ flattenNeed t, unproxy (HoonMap.put g.cond g.re (r, tag)) x = x := fun x hx => by
    rw [unproxy_put_ne _ _ _ _ _ (by have := (pre.treg x hx).1; omega)]
    exact unproxy_fix (pre.treg x hx).2
  have KR := kernLoop_regs t g.re [] _ g2 ops hk
  obtain ⟨K, hops, hrK, hcK, hg2⟩ := kernLoop_rd t g.re [] _ g2 ops hk
  rw [List.append_nil] at hops
  rw [hops] at ha hk KR
  have hc2 : g2.cond = HoonMap.put g.cond g.re (r, tag) := by rw [hg2]
  have hre2' : g.re + 1 ≤ g2.re := KR.2.1
  have hregK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g2.re := fun p hp x hx => by
    rcases KR.2.2 p hp with h0 | h0
    · cases h0
    · rcases h0 x hx with h1 | h1 | h1
      · rw [h1]; omega
      · have := (pre.treg x h1).1; omega
      · exact h1.2
  have hcel := (kernNeed_cel hk pre.nodup (fun x hx => Nat.lt_succ_of_lt (pre.treg x hx).1)).2
  have hd2 : g2.drop = false := by rw [hg2]; exact hd
  have P := prep_addOps g2 g' o K hd2 ha
  have hc' : g'.cond = HoonMap.put g.cond g.re (r, tag) :=
    (congrArg (fun x : Gen TM => x.cond) P.rest).trans hc2
  have hb2 : g2.blocks = g.blocks := by rw [hg2]
  have hPre := P.re_le
  refine front1_vw (s := ⟨g, so, sp⟩) (g' := g') (o := o) (K := K) M hpl (fun x => ?_) ?_ (fun k hk' => ?_)
    (fun p hp' x hx => Nat.lt_of_lt_of_le (hregK p hp' x hx) P.re_le) (fun d hd' => ?_) ?_
    (fun ρ hρ => by rw [hen] at hρ; exact hcK ρ hρ) (fun d hd' => ?_) heo
    (fun x hx => by rw [hen] at hx; exact hgT x hx)
  · have := P.blocks x
    rw [hb2] at this
    exact this
  · show g.re ≤ g'.re
    omega
  · have hk'' : k < g.re := hk'
    show HoonMap.get g'.cond k = HoonMap.get g.cond k
    rw [hc', HoonMap.get_put, if_neg (by omega)]
  · rw [hc', HoonMap.get_put]
    rcases hcel d hd' with h' | h'
    · rw [if_neg (by have := (pre.treg d h').1; omega)]; exact (pre.treg d h').2
    · have h1 : g.re + 1 ≤ d := h'.1
      rw [if_neg (by omega)]; exact pre.ok.cond_none (by omega)
  · exact RdOps.map _ hrK (fun ρ hρ => by
      have e1 : ρ = g.re := hρ
      show unproxy g'.cond ρ ∈ gS
      rw [e1, hc', unproxy_put_self]
      exact hgl r (by simp [flattenNeed]))
  · rcases hcel d hd' with h' | h'
    · exact Or.inr (by rw [hen]; exact h')
    · have h1 : g.re + 1 ≤ d := h'.1
      exact Or.inl (by show g.re ≤ d; omega)

/-- **A noun in parts, wanted whole** (Hoon lines 5058 to 5064): the cons in front of the block reads two new
registers, which stand as two entries at the block; then the two halves. -/
theorem vw_whole_pair {o d : Nat} {p q : Need} {rp rq : Nat → CM TM Unit}
    (lp : ∀ x, MeetLaw (rp x) o p (Need.this x))
    (vp : ∀ x, MeetVw (rp x) o p (Need.this x)) (vq : ∀ x, MeetVw (rq x) o q (Need.this x)) :
    MeetVw (do let h ← re; let t ← re; addOps o [Pole.con h t d]; rp h; rq t) o (Need.pair p q)
      (Need.this d) := by
  intro g g' so sp h pre tgt gS e M hpl hbare ho0 hgl hgT heo hen
  obtain ⟨hh, ga, e1, h⟩ := bindC_some h
  have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (hh, ga) := e1
  cases e1'
  obtain ⟨tt, gb, e2, h⟩ := bindC_some h
  have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (tt, gb) := e2
  cases e2'
  obtain ⟨_, gA, hA, h⟩ := bindC_some h
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  have hdt := pre.treg d (by simp [flattenNeed])
  have hdlt : d < g.re := hdt.1
  have nh : HoonMap.get g.cond g.re = none := pre.ok.cond_none (Nat.le_refl _)
  have nt : HoonMap.get g.cond (g.re + 1) = none := pre.ok.cond_none (Nat.le_succ _)
  obtain ⟨sA, hcA, hreA, huA⟩ := leaf_ops (Tg := fun tag => HoonMap.get g.tags o = some tag)
    (g2 := { g with re := g.re + 1 + 1 }) pre.ok pre.ho rfl (by show g.re ≤ g.re + 1 + 1; omega) (fun _ _ => rfl)
    (fun _ _ h => Or.inl h) hA (fun p hp x hx => by
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      show x < g.re + 1 + 1
      rcases hx with rfl | rfl | rfl <;> omega)
    (fun _ _ h => Or.inl h) (OpsCel.of_noSplit (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; rfl))
    (fun x hx => by
      simp only [opDsts, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_singleton] at hx
      subst hx; exact hdt.2)
    (by show [d].Nodup; exact nodup_one d)
    (fun x hx => by
      simp only [opDsts, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_singleton] at hx
      subst hx; exact (pre.tnd _ (by simp [flattenNeed])).fresh hdt.2)
  have hreA' : gA.re = g.re + 1 + 1 := hreA
  have hcA' : gA.cond = g.cond := hcA
  have DA : DefsG g gA (fun x => x ∈ flattenNeed (Need.this d)) :=
    leaf_dfs (g2 := { g with re := g.re + 1 + 1 }) pre.ok rfl (by show g.re ≤ g.re + 1 + 1; omega)
      (fun _ _ => rfl) hA _ (fun p hp x hx => Or.inr (by
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Opt.aliasDst, Option.some.injEq] at hx
        subst hx
        show unproxy g.cond d ∈ _
        rw [unproxy_fix hdt.2]; simp [flattenNeed]))
  have hdg : d ∉ gS := hgT d (by simp [flattenNeed])
  have MA : MSide ⟨gA, so, sp⟩ tgt gS := M.step sA hbare DA (fun r hr h => by
    simp only [flattenNeed, List.mem_singleton] at h
    exact hdg (by rw [← h]; exact hr))
  have hfl : flattenNeed e.sure.ned = [d] := by rw [hen]; rfl
  have P0 := prep_addOps { g with re := g.re + 1 + 1 } gA o [Pole.con g.re (g.re + 1) d] pre.ok.nodrop hA
  have P : Prep (at1 e.o [Pole.con g.re (g.re + 1) d]) g gA :=
    ⟨fun x => by rw [heo]; exact P0.blocks x, P0.rest, by rw [hreA']; omega⟩
  have R := front2_vw (s := ⟨g, so, sp⟩) (gb := gA) (e := e)
    (Eb := [{ e with sure := ⟨Need.this g.re, e.sure.lok⟩ },
      { e with sure := ⟨Need.this (g.re + 1), e.sure.lok⟩ }])
    (nw := [g.re, g.re + 1]) (K := [Pole.con g.re (g.re + 1) d]) M MA.ok P
    ⟨RdOps.cons (fun ρ hρ => by
        rcases rdCon (by omega) (by omega) hρ with h' | h'
        · rw [h']; exact List.mem_cons_self
        · rw [h']; exact List.mem_cons_of_mem _ List.mem_cons_self) (RdOps.nil _),
      (fun ρ hρ => by
        rw [hfl] at hρ
        rw [List.mem_singleton.1 hρ]
        exact Or.inr (by simp [aliasDst])),
      (fun p' hp' z hz => by
        simp only [List.mem_singleton] at hp'
        subst hp'
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hz
        rw [hfl]
        rcases hz with rfl | rfl | rfl
        · exact Or.inr (Nat.le_refl _)
        · exact Or.inr (Nat.le_succ _)
        · exact Or.inl (List.mem_singleton.2 rfl)),
      (fun ρ hρ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with rfl | rfl
        · exact Or.inr (Nat.le_refl _)
        · exact Or.inr (Nat.le_succ _))⟩
    (fun r hr => by rw [hfl] at hr; rw [List.mem_singleton.1 hr]; exact hdt.2)
    (by rw [heo]; exact hpl) (by rw [heo]; exact pre.ho)
    (fun q' hq' => by
      rcases List.mem_cons.1 hq' with h' | h'
      · rw [h']
      · rw [List.mem_singleton.1 h'])
    (fun ρ => by simp [flattenNeed])
    (fun ρ hρ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rw [hreA']
      rcases hρ with rfl | rfl <;> omega)
    (fun r hr => by rw [hfl] at hr; rw [List.mem_singleton.1 hr]; exact hdg)
  have H := vw_halves (lp g.re) (vp g.re) (vq (g.re + 1)) (so := so) (sp := sp) h1 h2 (sA.ok pre.ok)
    (Nat.lt_of_lt_of_le pre.ho sA.bo_le) (fun x hx => Nat.lt_of_lt_of_le (pre.lreg x hx) sA.re_le)
    (fun x hx => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hreA', hcA']
      rcases hx with rfl | rfl
      · exact ⟨by omega, nh⟩
      · exact ⟨by omega, nt⟩)
    (by simp [flattenNeed])
    (fun x hx hx' => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx'
      have := pre.lreg x hx
      omega) rfl rfl (fun x hx => (sA.treg ⟨pre.lreg x hx, pre.lnc x hx⟩).2)
    (fun x hx => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hx' : g.re ≤ x := by rcases hx with rfl | rfl <;> omega
      refine noDB_addOps hA pre.ok.nodrop (pre.ok.noDB_ge hx') (fun p hp d' hd' => ?_)
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [Opt.aliasDst, Option.some.injEq] at hd'
      subst hd'
      show unproxy g.cond _ ≠ x
      rw [unproxy_fix hdt.2]
      omega)
    MA hpl hbare ho0 hgl
    (fun x hx hm => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hlt : x < g.re := M.glt x hm
      rcases hx with rfl | rfl <;> omega)
    (e1 := { e with sure := ⟨Need.this g.re, e.sure.lok⟩ })
    (e2 := { e with sure := ⟨Need.this (g.re + 1), e.sure.lok⟩ }) heo rfl heo rfl
  exact then_at R H sA.bo_le sA.re_le
    (fun q' hq' => by
      rcases List.mem_cons.1 hq' with h' | h'
      · rw [h']
      · rw [List.mem_singleton.1 h'])
    (fun l _ h => h)
    (fun q' hq' x hx => Or.inl (by
      show g.re ≤ x
      rcases List.mem_cons.1 hq' with h' | h'
      · rw [h'] at hx
        simp only [flattenNeed, List.mem_singleton] at hx
        omega
      · rw [List.mem_singleton.1 h'] at hx
        simp only [flattenNeed, List.mem_singleton] at hx
        omega))

/-- **A pair against a `%lax` part** (Hoon lines 5004 to 5007): the ops of `+lax-parts` in front of the block
define the flag and the register of the whole; the halves stand as two entries at the block. -/
theorem vw_pair_lax {o gt r : Nat} {p q th tt : Need} {r1 r2 : CM TM Unit} (lp : MeetLaw r1 o p th)
    (vp : MeetVw r1 o p th) (vq : MeetVw r2 o q tt) :
    MeetVw (do addOps o (laxPartsOps gt r); r1; r2) o (Need.pair p q) (Need.lax gt r th tt) := by
  intro g g' so sp h pre tgt gS e M hpl hbare ho0 hgl hgT heo hen
  obtain ⟨_, gA, hA, h⟩ := bindC_some h
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  have hnd' : (gt :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup := pre.nodup
  have hg := (List.nodup_cons.1 hnd').1
  have hr := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1
  have hnd2 := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
  have hin : ∀ x ∈ flattenNeed th ++ flattenNeed tt, x ∈ flattenNeed (Need.lax gt r th tt) := fun x hx => by
    simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx)
  have hgt := pre.treg gt (by simp [flattenNeed])
  have hrt := pre.treg r (by simp [flattenNeed])
  obtain ⟨sA, hcA, hreA, _, huA⟩ := step_addOps hA pre.ok (fun p hp x hx => by
    simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [Opt.poleRegs, List.mem_singleton] at hx <;> subst hx
    · exact hgt.1
    · exact hrt.1) (fun tag => HoonMap.get g.tags o = some tag)
    (OpsCel.of_noSplit (fun p hp => by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl))
    (fun d hd => by
      simp only [opDsts, laxPartsOps, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hgt.2
      · exact hrt.2)
    (by
      show [gt, r].Nodup
      exact List.nodup_cons.2 ⟨fun hm => hg (by rw [List.mem_singleton.1 hm]; exact List.mem_cons_self),
        nodup_one r⟩)
    (fun d hd => by
      simp only [opDsts, laxPartsOps, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact (pre.tnd _ (by simp [flattenNeed])).fresh hgt.2
      · exact (pre.tnd _ (by simp [flattenNeed])).fresh hrt.2)
  have laxh := laxIn_lax pre.lax
  have DA : DefsG g gA (fun x => x ∈ flattenNeed (Need.lax gt r th tt)) :=
    defsG_addOps hA pre.ok.nodrop g.re _ (fun p hp d hd => Or.inr (by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Opt.aliasDst, Option.some.injEq] at hd <;> subst hd
      · rw [unproxy_fix hgt.2]; simp [flattenNeed]
      · rw [unproxy_fix hrt.2]; simp [flattenNeed]))
  have MA : MSide ⟨gA, so, sp⟩ tgt gS := M.step sA hbare DA (fun x hx h => hgT x h hx)
  have hfl : flattenNeed e.sure.ned = gt :: r :: (flattenNeed th ++ flattenNeed tt) := by rw [hen]; rfl
  have P0 := prep_addOps g gA o (laxPartsOps gt r) pre.ok.nodrop hA
  have P : Prep (at1 e.o (laxPartsOps gt r)) g gA := by rw [heo]; exact P0
  have hreA' : gA.re = g.re := hreA
  have R := front2_vw (s := ⟨g, so, sp⟩) (gb := gA) (e := e)
    (Eb := [{ e with sure := ⟨th, e.sure.lok⟩ }, { e with sure := ⟨tt, e.sure.lok⟩ }])
    (nw := flattenNeed th ++ flattenNeed tt) (K := laxPartsOps gt r) M MA.ok P
    ⟨RdOps.of_noReads (fun op hop => by
        simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with rfl | rfl <;> exact rdImm _ _),
      (fun ρ hρ => by
        rw [hfl] at hρ
        rcases List.mem_cons.1 hρ with h' | h'
        · exact Or.inr (by rw [h']; simp [laxPartsOps, aliasDst])
        · rcases List.mem_cons.1 h' with h' | h'
          · exact Or.inr (by rw [h']; simp [laxPartsOps, aliasDst])
          · exact Or.inl h'),
      (fun p' hp' z hz => by
        simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rw [hfl]
        rcases hp' with rfl | rfl <;> simp only [Opt.poleRegs, List.mem_singleton] at hz <;> subst hz
        · exact Or.inl List.mem_cons_self
        · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)),
      (fun ρ hρ => Or.inl (by rw [hen]; exact hin ρ hρ))⟩
    (fun x hx => by rw [hen] at hx; exact (pre.treg x hx).2)
    (by rw [heo]; exact hpl) (by rw [heo]; exact pre.ho)
    (fun q' hq' => by
      rcases List.mem_cons.1 hq' with h' | h'
      · rw [h']
      · rw [List.mem_singleton.1 h'])
    (fun ρ => by
      constructor
      · intro h
        rcases List.mem_append.1 h with h | h
        · exact ⟨_, List.mem_cons_self, h⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · rintro ⟨q', hq', h⟩
        rcases List.mem_cons.1 hq' with h' | h'
        · rw [h'] at h; exact List.mem_append_left _ h
        · rw [List.mem_singleton.1 h'] at h; exact List.mem_append_right _ h)
    (fun ρ hρ => by rw [hreA']; exact (pre.treg ρ (hin ρ hρ)).1)
    (fun x hx => by rw [hen] at hx; exact hgT x hx)
  have H := vw_halves lp vp vq (so := so) (sp := sp) h1 h2 (sA.ok pre.ok) (Nat.lt_of_lt_of_le pre.ho sA.bo_le)
    (fun x hx => Nat.lt_of_lt_of_le (pre.lreg x hx) sA.re_le) (fun x hx => sA.treg (pre.treg x (hin x hx))) hnd2
    (fun x hx hx' => pre.apart x hx (hin x hx')) (laxIn_mono th laxh.1) (laxIn_mono tt laxh.2)
    (fun x hx => (sA.treg ⟨pre.lreg x hx, pre.lnc x hx⟩).2)
    (fun x hx => noDB_addOps hA pre.ok.nodrop (pre.tnd x (hin x hx)) (fun p hp d hd => by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Opt.aliasDst, Option.some.injEq] at hd <;> subst hd
      · rw [unproxy_fix hgt.2]; exact fun e => hg (by rw [e]; exact List.mem_cons_of_mem _ hx)
      · rw [unproxy_fix hrt.2]; exact fun e => hr (by rw [e]; exact hx)))
    MA hpl hbare ho0 hgl (fun x hx => hgT x (hin x hx))
    (e1 := { e with sure := ⟨th, e.sure.lok⟩ }) (e2 := { e with sure := ⟨tt, e.sure.lok⟩ }) heo rfl heo rfl
  exact then_at R H sA.bo_le sA.re_le
    (fun q' hq' => by
      rcases List.mem_cons.1 hq' with h' | h'
      · rw [h']
      · rw [List.mem_singleton.1 h'])
    (fun l _ h => h)
    (fun q' hq' x hx => Or.inr (by
      rw [hen]
      rcases List.mem_cons.1 hq' with h' | h'
      · rw [h'] at hx; exact hin x (List.mem_append_left _ hx)
      · rw [List.mem_singleton.1 h'] at hx; exact hin x (List.mem_append_right _ hx)))

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.front1_vw
#print axioms Formalization.SkaModel.Total.front2_vw
#print axioms Formalization.SkaModel.Total.vw_halves
#print axioms Formalization.SkaModel.Total.vw_pair_pair
#print axioms Formalization.SkaModel.Total.vw_kern
#print axioms Formalization.SkaModel.Total.vw_whole_pair
#print axioms Formalization.SkaModel.Total.vw_pair_lax
