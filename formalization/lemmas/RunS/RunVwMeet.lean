import lemmas.RunS.RunVwFold
import lemmas.RunS.RunFrontVSite
import lemmas.RunS.RunFrontVHalf
import lemmas.RunS.RunMeetLax
import lemmas.RunS.RunMeetRd
import lemmas.RunS.RunVwCut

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
      HoonMap.get sp o = none → Bare ⟨g, so, sp⟩ o →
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
  intro g g' so sp h pre tgt gS e M hpl hbare hgl hgt heo hen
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
    (hbare : Bare ⟨g, so, sp⟩ o) (hgl : ∀ r ∈ flattenNeed p ++ flattenNeed q, r ∈ gS)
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
  have A := (vp g g1 so sp h1 pre1 tgt gS e1 M hpl hbare (fun r hr => hgl r (List.mem_append_left _ hr))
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
  have B := vq g1 g2 so sp h2 pre2 tgt gS e2 M1 hpl hbare1 (fun r hr => hgl r (List.mem_append_right _ hr))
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
  intro g g' so sp h pre tgt gS e M hpl hbare hgl hgt heo hen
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
    (laxIn_pair pre.lax).1 (laxIn_pair pre.lax).2 pre.lnc pre.tnd M hpl hbare hgl hgt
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
  intro g g' so sp h pre tgt gS e M hpl hbare hgl hgT heo hen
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
  intro g g' so sp h pre tgt gS e M hpl hbare hgl hgT heo hen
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
    MA hpl hbare hgl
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
  intro g g' so sp h pre tgt gS e M hpl hbare hgl hgT heo hen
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
    MA hpl hbare hgl (fun x hx => hgT x (hin x hx))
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

/-- **A pair against a need with its own register** (Hoon lines 4999 to 5003): the entry read as three entries
at the block, the register of the whole and the two halves; `+whole-into` meets the first, the halves ride. -/
theorem vw_pair_both {o rt : Nat} {p q th tt : Need} {rw' r1 r2 : CM TM Unit}
    (lw : MeetLaw rw' o (Need.pair p q) (Need.this rt)) (lp : MeetLaw r1 o p th)
    (vw : MeetVw rw' o (Need.pair p q) (Need.this rt)) (vp : MeetVw r1 o p th) (vq : MeetVw r2 o q tt) :
    MeetVw (do rw'; r1; r2) o (Need.pair p q) (Need.both rt th tt) := by
  intro g g' so sp h pre tgt gS e M hpl hbare hgl hgT heo hen
  obtain ⟨_, gA, hA, h⟩ := bindC_some h
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  have hnd' : (rt :: (flattenNeed th ++ flattenNeed tt)).Nodup := pre.nodup
  have hrn := (List.nodup_cons.1 hnd').1
  have hnd2 := (List.nodup_cons.1 hnd').2
  have hin : ∀ x ∈ flattenNeed th ++ flattenNeed tt, x ∈ flattenNeed (Need.both rt th tt) := fun x hx => by
    simp only [flattenNeed, List.mem_cons]; exact Or.inr hx
  have hrt := pre.treg rt (by simp [flattenNeed])
  have preW : MPre o g (Need.pair p q) (Need.this rt) := ⟨pre.ok, pre.ho, pre.lreg,
    fun x hx => by simp only [flattenNeed, List.mem_singleton] at hx; subst hx; exact hrt,
    by simp [flattenNeed], fun x hx hx' => by
      simp only [flattenNeed, List.mem_singleton] at hx'
      exact pre.apart x hx (by rw [hx']; simp [flattenNeed]), rfl, pre.lnc,
    fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx; subst hx; exact pre.tnd _ (by simp [flattenNeed])⟩
  obtain ⟨sA, _, DA, _⟩ := lw g gA hA preW
  have lb := laxIn_both pre.lax
  have hrg : rt ∉ gS := hgT rt (by simp [flattenNeed])
  have MA : MSide ⟨gA, so, sp⟩ tgt gS := M.step sA hbare DA (fun x hx h' => by
    simp only [flattenNeed, List.mem_singleton] at h'
    exact hrg (by rw [← h']; exact hx))
  have hfl : flattenNeed e.sure.ned = rt :: (flattenNeed th ++ flattenNeed tt) := by rw [hen]; rfl
  obtain ⟨e0, he0⟩ : ∃ x : LazyEnt LS, x = { e with sure := ⟨Need.this rt, e.sure.lok⟩ } := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ x : LazyEnt LS, x = { e with sure := ⟨th, e.sure.lok⟩ } := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ x : LazyEnt LS, x = { e with sure := ⟨tt, e.sure.lok⟩ } := ⟨_, rfl⟩
  have o0 : e0.o = o := by rw [he0]; exact heo
  have o1 : e1.o = o := by rw [he1]; exact heo
  have o2 : e2.o = o := by rw [he2]; exact heo
  have n0 : e0.sure.ned = Need.this rt := by rw [he0]
  have n1 : e1.sure.ned = th := by rw [he1]
  have n2 : e2.sure.ned = tt := by rw [he2]
  have hEb : ∀ q' ∈ [e0, e1, e2], q'.o = e.o := fun q' hq' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with h'' | h'' | h''
    · rw [h'', o0, heo]
    · rw [h'', o1, heo]
    · rw [h'', o2, heo]
  have hEr : ∀ ρ, ρ ∈ flattenNeed e.sure.ned ↔ ∃ q' ∈ [e0, e1, e2], ρ ∈ flattenNeed q'.sure.ned := fun ρ => by
    rw [hfl]
    constructor
    · intro h'
      rcases List.mem_cons.1 h' with h' | h'
      · exact ⟨e0, List.mem_cons_self, by rw [n0, h']; exact List.mem_cons_self⟩
      · rcases List.mem_append.1 h' with h' | h'
        · exact ⟨e1, List.mem_cons_of_mem _ List.mem_cons_self, by rw [n1]; exact h'⟩
        · exact ⟨e2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by rw [n2]; exact h'⟩
    · rintro ⟨q', hq', h'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with h'' | h'' | h''
      · rw [h'', n0] at h'
        simp only [flattenNeed, List.mem_singleton] at h'
        rw [h']; exact List.mem_cons_self
      · rw [h'', n1] at h'; exact List.mem_cons_of_mem _ (List.mem_append_left _ h')
      · rw [h'', n2] at h'; exact List.mem_cons_of_mem _ (List.mem_append_right _ h')
  have R := regroup_vw (e := e) (Eb := [e0, e1, e2]) M
    (fun x hx => by rw [hen] at hx; exact (pre.treg x hx).2) (by rw [heo]; exact hpl)
    (by rw [heo]; exact pre.ho) hEb hEr (fun ρ hρ => by rw [hen] at hρ; exact (pre.treg ρ hρ).1)
    (fun x hx => by rw [hen] at hx; exact hgT x hx)
  have A := (vw g gA so sp hA preW tgt gS e0 M hpl hbare hgl (fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx
      rw [hx]; exact hrg) o0 n0).frame [e1, e2] []
    (fun q' hq' => by
      show q'.o < g.bo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with h'' | h''
      · rw [h'', o1]; exact pre.ho
      · rw [h'', o2]; exact pre.ho)
    (fun q' hq' hs => by
      rw [List.mem_singleton.1 hq'] at hs
      have hs' : (HoonMap.get sp e0.o).isSome = true := hs
      rw [o0, hpl] at hs'
      exact absurd hs' (by simp))
    (fun q' hq' x hx => by
      have hx' : x ∈ flattenNeed th ++ flattenNeed tt := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with h'' | h''
        · rw [h'', n1] at hx; exact List.mem_append_left _ hx
        · rw [h'', n2] at hx; exact List.mem_append_right _ hx
      refine ⟨(pre.treg x (hin x hx')).1, fun hm => ?_⟩
      rcases mem_sideRegs.1 hm with h' | ⟨q0, hq0, h'⟩
      · exact hgT x (hin x hx') h'
      · rw [List.mem_singleton.1 hq0, n0] at h'
        simp only [flattenNeed, List.mem_singleton] at h'
        exact hrn (by rw [← h']; exact hx'))
    (fun x hx => by cases hx)
    (fun F _ => EntFar.of_noJmp MA.ok.sofp MA.tnj MA.tso _)
  simp only [List.append_nil, List.nil_append, List.singleton_append, List.cons_append] at A
  have H := vw_halves lp vp vq (so := so) (sp := sp) h1 h2 (sA.ok pre.ok) (Nat.lt_of_lt_of_le pre.ho sA.bo_le)
    (fun x hx => Nat.lt_of_lt_of_le (pre.lreg x hx) sA.re_le) (fun x hx => sA.treg (pre.treg x (hin x hx))) hnd2
    (fun x hx hx' => pre.apart x hx (hin x hx')) lb.1 lb.2
    (fun x hx => (sA.treg ⟨pre.lreg x hx, pre.lnc x hx⟩).2)
    (fun x hx => DA x (pre.treg x (hin x hx)).1 (fun h => by
      simp only [flattenNeed, List.mem_singleton] at h
      exact hrn (by rw [← h]; exact hx)) (pre.tnd x (hin x hx)))
    MA hpl hbare hgl (fun x hx => hgT x (hin x hx)) (e1 := e1) (e2 := e2) o1 n1 o2 n2
  have AH := A.then H sA.bo_le sA.re_le (fun q' hq' => Or.inr ⟨q', List.mem_cons_of_mem _ hq', rfl⟩)
    (fun l _ h => h)
    (fun x hx => Or.inr (by
      rcases mem_sideRegs.1 hx with h' | ⟨q', hq', h'⟩
      · exact mem_sideRegs.2 (Or.inl h')
      · exact mem_sideRegs.2 (Or.inr ⟨q', List.mem_cons_of_mem _ hq', h'⟩)))
  exact then_at R AH (Nat.le_refl _) (Nat.le_refl _) hEb (fun l _ h => h)
    (fun q' hq' x hx => Or.inr ((hEr x).2 ⟨q', hq', hx⟩))

/-! ## 5. The cut of `+meet-lax` -/

/-- **The view law of the blocks of `+meet-lax`** (the cut), the text of `cut_vw` of track V (`RunVwCut.lean`):
the entry at the cut block gives two entries at the two branch blocks, on the copies of its need. -/
def CutVw : Prop :=
  ∀ (s : GenSf TM) (o : Nat) (b : Blob) (tag : List Nat) (g : Nat) (t t0 t1 : Need) (R : Nat) (j0 : Jmp),
    StOK s → o < s.g.bo → HoonMap.get s.g.tags o = some tag → HoonMap.get s.g.blocks o = some b →
    b.par = [] → b.fin = Termin.hop j0 → g < s.g.re → HoonMap.get s.g.cond g = none → s.g.re ≤ R →
    (∀ x ∈ flattenNeed t, x < s.g.re ∧ HoonMap.get s.g.cond x = none) → (flattenNeed t).Nodup →
    Shape t0 t → Shape t1 t → (flattenNeed t0).Nodup → (flattenNeed t1).Nodup →
    (∀ x ∈ flattenNeed t0, x ∉ flattenNeed t1) →
    (∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → s.g.re ≤ x ∧ x < R) →
    Bare s o → HoonMap.get s.sofp o = none →
    ∀ (tgt : Nat) (gS : List Nat), g ∈ gS → (∀ r ∈ gS, r < s.g.re) → (∀ r ∈ flattenNeed t, r ∉ gS) →
    (∀ y b0, HoonMap.get s.g.blocks y = some b0 → tgt ∉ finTargets b0.fin) → HoonMap.get s.soft tgt = none →
    tgt < s.g.bo →
    ∀ (e e0 e1 : LazyEnt LS), e.o = o → e.sure.ned = t → e0.o = s.g.bo → e0.sure.ned = t0 →
      e1.o = s.g.bo + 1 → e1.sure.ned = t1 →
      VwG s ⟨cutG s.g o b tag g t t0 t1 R, s.soft, s.sofp⟩ [e] tgt gS [e0, e1] tgt gS

/-- **A `%lax` need of the noun** (`+meet-lax`, Hoon 5073): the cut, then `+meet` from the register in the block
of flag 0 with the entry of the other block riding, then `+meet` from the parts in the block of flag 1. -/
theorem vw_lax (HC : CutVw) {o g r : Nat} {h tt t : Need}
    (l0 : ∀ o0 t0, MeetLaw (meet o0 (Need.this r) t0) o0 (Need.this r) t0)
    (v0 : ∀ o0 t0, MeetVw (meet o0 (Need.this r) t0) o0 (Need.this r) t0)
    (v1 : ∀ o1 t1, MeetVw (meet o1 (Need.pair h tt) t1) o1 (Need.pair h tt) t1) :
    MeetVw (meetLax o g r h tt t) o (Need.lax g r h tt) t := by
  intro G G' so sp hm pre tgt gS e M hpl hbare hgl hgT heo hen
  have hd := pre.ok.nodrop
  obtain ⟨tag, b, j0, t0, t1, R, G4, htag, hb, hpar, hfin, hR, sh0, sh1, nd0, nd1, hap01, hfresh, hm0, hm1⟩ :=
    meetLax_open hm hd pre.ho
  have hg : g < G.re := pre.lreg g (by simp [flattenNeed])
  have hr : r < G.re := pre.lreg r (by simp [flattenNeed])
  have ho : o < G.bo := pre.ho
  have hinl : ∀ x ∈ flattenNeed h ++ flattenNeed tt, x ∈ flattenNeed (Need.lax g r h tt) := fun x hx => by
    simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx)
  have sC := cut_step (g := g) (t := t) (t0 := t0) (t1 := t1) (R := R) pre.ok pre.ho htag hb hpar hfin hg hR
    (fun x hx => (pre.treg x hx).1) hfresh pre.nodup sh0 sh1 (pre.lnc g (by simp [flattenNeed]))
    (fun x hx => (pre.treg x hx).2) (fun x hx => (pre.tnd x hx).fresh (pre.treg x hx).2)
  obtain ⟨e0, he0⟩ : ∃ x : LazyEnt LS, x = { e with o := G.bo, sure := ⟨t0, e.sure.lok⟩ } := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ x : LazyEnt LS, x = { e with o := G.bo + 1, sure := ⟨t1, e.sure.lok⟩ } := ⟨_, rfl⟩
  have o0 : e0.o = G.bo := by rw [he0]
  have o1 : e1.o = G.bo + 1 := by rw [he1]
  have n0 : e0.sure.ned = t0 := by rw [he0]
  have n1 : e1.sure.ned = t1 := by rw [he1]
  have C := HC ⟨G, so, sp⟩ o b tag g t t0 t1 R j0 M.ok pre.ho htag hb hpar hfin hg
    (pre.lnc g (by simp [flattenNeed])) hR pre.treg pre.nodup sh0 sh1 nd0 nd1 hap01 hfresh hbare hpl tgt gS
    (hgl g (by simp [flattenNeed])) M.glt hgT M.tnj M.tso M.tlt e e0 e1 heo hen o0 n0 o1 n1
  obtain ⟨G3, hG3⟩ : ∃ G3, G3 = cutG G o b tag g t t0 t1 R := ⟨_, rfl⟩
  have C' : VwG ⟨G, so, sp⟩ ⟨G3, so, sp⟩ [e] tgt gS [e0, e1] tgt gS := by rw [hG3]; exact C
  rw [← hG3] at hm0 sC
  have hre3 : G3.re = R + 1 := by rw [hG3]; rfl
  have hbo3 : G3.bo = G.bo + 5 := by rw [hG3]; rfl
  have hc3 : ∀ x, x ≠ R → HoonMap.get G3.cond x = HoonMap.get G.cond x := fun x hx => by
    rw [hG3]
    show HoonMap.get (HoonMap.put G.cond R (g, tag)) x = _
    rw [HoonMap.get_put, if_neg hx]
  have ok3 := sC.ok pre.ok
  have fresh3 : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → x < G3.re ∧ HoonMap.get G3.cond x = none :=
    fun x hx => by
      have := hfresh x hx
      rw [hre3, hc3 x (by omega)]
      exact ⟨by omega, pre.ok.cond_none this.1⟩
  have DC : DefsG G G3 (fun x => x ∈ flattenNeed t) := by rw [hG3]; exact cut_dfs pre.ok hb hpar hR pre.treg
  have pre0 : MPre G.bo G3 (Need.this r) t0 := ⟨ok3, by rw [hbo3]; omega,
    fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx
      rw [hx, hre3]; omega,
    fun x hx => fresh3 x (Or.inl hx), nd0,
    fun x hx hx' => by
      simp only [flattenNeed, List.mem_singleton] at hx
      have := hfresh x (Or.inl hx'); omega,
    by rw [sh0.lax_in]; exact pre.lax,
    fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx
      rw [hx, hc3 r (by omega)]; exact pre.lnc r (by simp [flattenNeed]),
    fun x hx => by rw [hG3]; exact cut_noDB_new pre.ok hb hpar hR pre.treg (hfresh x (Or.inl hx)).1⟩
  obtain ⟨s0, _, D0, _⟩ := l0 G.bo t0 G3 G4 hm0 pre0
  have ok4 := s0.ok ok3
  have hbo4 : G.bo + 5 ≤ G4.bo := by rw [← hbo3]; exact s0.bo_le
  have hre4 : R + 1 ≤ G4.re := by rw [← hre3]; exact s0.re_le
  have pre1 : MPre (G.bo + 1) G4 (Need.pair h tt) t1 := ⟨ok4, by omega,
    fun x hx => by
      have := pre.lreg x (hinl x hx); omega,
    fun x hx => s0.treg (fresh3 x (Or.inr hx)), nd1,
    fun x hx hx' => by
      have := pre.lreg x (hinl x hx); have := hfresh x (Or.inr hx'); omega,
    by rw [sh1.lax_in]; exact pre.lax,
    fun x hx => (s0.treg ⟨by rw [hre3]; have := pre.lreg x (hinl x hx); omega, by
      rw [hc3 x (by have := pre.lreg x (hinl x hx); omega)]; exact pre.lnc x (hinl x hx)⟩).2,
    fun x hx => D0 x (by rw [hre3]; have := hfresh x (Or.inr hx); omega) (fun h' => hap01 x h' hx)
      (by rw [hG3]; exact cut_noDB_new pre.ok hb hpar hR pre.treg (hfresh x (Or.inr hx)).1)⟩
  -- the sides
  have hgl' : ∀ x ∈ gS, x < G.re := M.glt
  have M3 : MSide ⟨G3, so, sp⟩ tgt gS := M.step sC hbare DC (fun x hx h' => hgT x h' hx)
  have hb0 : Bare ⟨G3, so, sp⟩ G.bo := Bare.of_ge M.ok (Nat.le_refl _)
  have hb1 : Bare ⟨G4, so, sp⟩ (G.bo + 1) := Bare.of_ge M.ok (Nat.le_succ _)
  have hp0 : HoonMap.get sp G.bo = none := sofp_none_of_ge M.ok (Nat.le_refl _)
  have hp1 : HoonMap.get sp (G.bo + 1) = none := sofp_none_of_ge M.ok (Nat.le_succ _)
  have M4 : MSide ⟨G4, so, sp⟩ tgt gS := M3.step s0 hb0 D0 (fun x hx h' => by
    have := hfresh x (Or.inl h'); have := hgl' x hx; omega)
  have A := (v0 G.bo t0 G3 G4 so sp hm0 pre0 tgt gS e0 M3 hp0 hb0
      (fun x hx => by
        simp only [flattenNeed, List.mem_singleton] at hx
        rw [hx]; exact hgl r (by simp [flattenNeed]))
      (fun x hx hm' => by have := hfresh x (Or.inl hx); have := hgl' x hm'; omega) o0 n0).frame [e1] []
    (fun q' hq' => by
      rw [List.mem_singleton.1 hq']
      show e1.o < G3.bo
      rw [o1, hbo3]; omega)
    (fun q' hq' hs => by
      rw [List.mem_singleton.1 hq'] at hs
      have hs' : (HoonMap.get sp e0.o).isSome = true := hs
      rw [o0, hp0] at hs'
      exact absurd hs' (by simp))
    (fun q' hq' x hx => by
      rw [List.mem_singleton.1 hq', n1] at hx
      refine ⟨(fresh3 x (Or.inr hx)).1, fun hm' => ?_⟩
      rcases mem_sideRegs.1 hm' with h' | ⟨q0, hq0, h'⟩
      · have := hfresh x (Or.inr hx); have := hgl' x h'; omega
      · rw [List.mem_singleton.1 hq0, n0] at h'
        exact hap01 x h' hx)
    (fun x hx => by cases hx)
    (fun F _ => EntFar.of_noJmp M4.ok.sofp M4.tnj M4.tso _)
  simp only [List.append_nil, List.nil_append, List.singleton_append] at A
  have B := v1 (G.bo + 1) t1 G4 G' so sp hm1 pre1 tgt gS e1 M4 hp1 hb1
    (fun x hx => hgl x (hinl x hx))
    (fun x hx hm' => by have := hfresh x (Or.inr hx); have := hgl' x hm'; omega) o1 n1
  have AB := A.then B s0.bo_le s0.re_le (fun q' hq' => Or.inr ⟨q', List.mem_cons_of_mem _ hq', rfl⟩)
    (fun l _ h => h)
    (fun x hx => Or.inr (by
      rcases mem_sideRegs.1 hx with h' | ⟨q', hq', h'⟩
      · exact mem_sideRegs.2 (Or.inl h')
      · exact mem_sideRegs.2 (Or.inr ⟨q', List.mem_cons_of_mem _ hq', h'⟩)))
  exact C'.then AB sC.bo_le sC.re_le
    (fun q' hq' => Or.inl (by
      show G.bo ≤ q'.o
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with h'' | h''
      · rw [h'', o0]; exact Nat.le_refl _
      · rw [h'', o1]; exact Nat.le_succ _))
    (fun l _ h => h)
    (fun x hx => by
      rcases mem_sideRegs.1 hx with h' | ⟨q', hq', h'⟩
      · exact Or.inr (mem_sideRegs.2 (Or.inl h'))
      · refine Or.inl ?_
        show G.re ≤ x
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with h'' | h''
        · rw [h'', n0] at h'; exact (hfresh x (Or.inl h')).1
        · rw [h'', n1] at h'; exact (hfresh x (Or.inr h')).1)

/-! ## 6. The view law of `+meet` -/

/-- The three arms, by the induction of `meet_all` (`RunMeetLax.lean`), from the view law of the movable case
(`HM`) and of the cut (`HC`). The laws without view (`meet_law`, `whole_law`) speak of the semantics,
so they are read at the library of the rows; only their clauses about the state are used. -/
theorem vw_all (HM : ∀ o l t, MeetVw (do let ops ← meetMoves o l t; addOps o ops) o l t) (HC : CutVw) :
    ∀ n : Nat,
    (∀ o l t, 3 * Need.lsize l + 2 ≤ n → MeetVw (meet o l t) o l t) ∧
    (∀ o l d, 3 * Need.lsize l + 1 ≤ n → MeetVw (wholeInto o l d) o l (Need.this d)) ∧
    (∀ o g r h tt t, 3 * Need.lsize (Need.lax g r h tt) ≤ n →
      MeetVw (meetLax o g r h tt t) o (Need.lax g r h tt) t)
  | 0 => ⟨fun _ _ _ h => by omega, fun _ _ _ h => by omega,
      fun _ _ _ _ _ _ h => by simp only [Need.lsize] at h; omega⟩
  | n + 1 => by
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨ihM, ihW, ihL⟩ := vw_all HM HC n
    refine ⟨?_, ?_, ?_⟩
    · intro o l t hn
      rw [meet.eq_def]
      by_cases ht : t = Need.none
      · rw [if_pos ht, ht]; exact vw_none o l
      rw [if_neg ht]
      by_cases hmv : movable (needToOrd l) (needToOrd t) = true
      · rw [if_pos hmv]; exact HM o l t
      rw [if_neg hmv]
      cases l with
      | none => intro g g' so sp h _; first | cases h | exact (noneC_some h).elim
      | both _ _ _ => intro g g' so sp h _; first | cases h | exact (noneC_some h).elim
      | lax g r h tt => exact ihL o g r h tt t (by omega)
      | this r => exact vw_kern o r t
      | pair p q =>
        have hp : 3 * Need.lsize p + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        have hq : 3 * Need.lsize q + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        cases t with
        | none => exact (ht rfl).elim
        | this rt => exact ihW o (Need.pair p q) rt (by omega)
        | pair tp tq => exact vw_pair_pair (meet_law o p tp) (ihM o p tp hp) (ihM o q tq hq)
        | both rt th tt =>
          exact vw_pair_both (whole_law o (Need.pair p q) rt) (meet_law o p th)
            (ihW o (Need.pair p q) rt (by omega)) (ihM o p th hp) (ihM o q tt hq)
        | lax g r th tt => exact vw_pair_lax (meet_law o p th) (ihM o p th hp) (ihM o q tt hq)
    · intro o l d hn
      cases l with
      | none => rw [wholeInto]; intro g g' so sp h _; first | cases h | exact (noneC_some h).elim
      | both _ _ _ => rw [wholeInto]; intro g g' so sp h _; first | cases h | exact (noneC_some h).elim
      | lax g r h tt => rw [wholeInto]; exact ihL o g r h tt (Need.this d) (by omega)
      | this r =>
        rw [wholeInto]
        have e : (do let s ← proxy r o; addOps o [Pole.mov s d] : CM TM Unit) =
            (do let ops ← meetMoves o (Need.this r) (Need.this d); addOps o ops) := by
          simp only [meetMoves, bind_assoc, pure_bind]
        rw [e]
        exact HM o (Need.this r) (Need.this d)
      | pair p q =>
        rw [wholeInto]
        exact vw_whole_pair (fun x => whole_law o p x)
          (fun x => ihW o p x (by simp only [Need.lsize] at hn; omega))
          (fun x => ihW o q x (by simp only [Need.lsize] at hn; omega))
    · intro o g r h tt t hn
      exact vw_lax HC (fun o0 t0 => meet_law o0 (Need.this r) t0)
        (fun o0 t0 => ihM o0 (Need.this r) t0 (by simp only [Need.lsize] at hn ⊢; omega))
        (fun o1 t1 => ihM o1 (Need.pair h tt) t1 (by simp only [Need.lsize] at hn ⊢; omega))

/-- **The view law of `+meet`** (Hoon line 4975), from the view law of the movable case and of the cut. -/
theorem meet_vw_of (HM : ∀ o l t, MeetVw (do let ops ← meetMoves o l t; addOps o ops) o l t) (HC : CutVw)
    (o : Nat) (l t : Need) : MeetVw (meet o l t) o l t :=
  (vw_all HM HC (3 * Need.lsize l + 2)).1 o l t (Nat.le_refl _)

/-! ## 7. The movable case, and the law from the cut alone -/

/-- **The movable case** (`+meet-moves`, Hoon line 5011, then `+add-ops`): one front with new proxies, by
`meetMoves_rd` of track W (`RunMeetRd.lean`). -/
theorem moves_vw (o : Nat) (l t : Need) : MeetVw (do let ops ← meetMoves o l t; addOps o ops) o l t := by
  intro g g' so sp h pre tgt gS e M hpl hbare hgl hgT heo hen
  obtain ⟨K, g1, hm, ha⟩ := bindC_some h
  obtain ⟨hrd, hcov, hdst, MO⟩ := meetMoves_rd hm pre.ok.nodrop (fun k e hk => (pre.ok.cond_lt hk).1) pre.lreg
    (fun x hx => (pre.treg x hx).1) pre.nodup pre.apart (fun x hx => (pre.treg x hx).2)
  have hd1 : g1.drop = false := by rw [MO.rest]; exact pre.ok.nodrop
  have P := prep_addOps g1 g' o K hd1 ha
  have eb : g1.blocks = g.blocks := by rw [MO.rest]
  have ec : g'.cond = g1.cond := by rw [P.rest]
  refine front1_vw (s := ⟨g, so, sp⟩) (g' := g') (K := K) M hpl (fun x => ?_) (Nat.le_trans MO.re_le P.re_le)
    (fun k hk => by rw [ec]; exact MO.cond_old k hk)
    (fun p hp r hr => Nat.lt_of_lt_of_le (MO.kregs p hp r hr) P.re_le)
    (fun d hd => by rw [ec]; exact (hdst d hd).2)
    (by rw [ec]; exact hrd.mono (fun ρ hρ => hgl ρ hρ))
    (fun ρ hρ => by rw [hen] at hρ; exact hcov ρ hρ)
    (fun d hd => Or.inr (by rw [hen]; exact (hdst d hd).1)) heo
    (fun r hr => by rw [hen] at hr; exact hgT r hr)
  have := P.blocks x
  rw [eb] at this
  exact this

/-- **The cut of `+meet-lax`**: `cut_vw` of track V (`RunVwCut.lean`). -/
theorem cutVw : CutVw :=
  fun s o b tag g t t0 t1 R j0 hok ho htag hb hpar hfin hg hgc hR ht hnd sh0 sh1 nd0 nd1 hap hfresh hbare hsp
      tgt gS hgS hgl htg hnj hso htb e e0 e1 he hen he0 hn0 he1 hn1 =>
    cut_vw (j0 := j0) hok ho htag hb hpar hfin hg hgc hR ht hnd sh0 sh1 nd0 nd1 hap hfresh hbare hsp hgS hgl htg
      hnj hso htb he hen he0 hn0 he1 hn1

/-- **The view law of `+meet`** (Hoon line 4975). -/
theorem meet_vw (o : Nat) (l t : Need) : MeetVw (meet o l t) o l t :=
  meet_vw_of moves_vw cutVw o l t

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.front1_vw
#print axioms Formalization.SkaModel.Total.front2_vw
#print axioms Formalization.SkaModel.Total.vw_halves
#print axioms Formalization.SkaModel.Total.vw_pair_pair
#print axioms Formalization.SkaModel.Total.vw_kern
#print axioms Formalization.SkaModel.Total.vw_whole_pair
#print axioms Formalization.SkaModel.Total.vw_pair_lax
#print axioms Formalization.SkaModel.Total.vw_pair_both
#print axioms Formalization.SkaModel.Total.vw_lax
#print axioms Formalization.SkaModel.Total.meet_vw_of
#print axioms Formalization.SkaModel.Total.moves_vw
#print axioms Formalization.SkaModel.Total.meet_vw
#print axioms Formalization.SkaModel.Total.cutVw
