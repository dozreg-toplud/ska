import lemmas.RunS.RunVwKit4

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view clauses of the law: the combinators of the bundle (track V, run four, 2026-12-23)

The field `vw` of `Post` / `PostN0` (`RunLaw.lean`, `RunNext.lean`) is the bundle `VwF` / `VwN` of the three view
clauses (`RunVwDef.lean`).  This file has what a compositional site pays with:

* `viewE_eq`, `SrcNDv.eq`: the view and (SRC-ND) read the blocks, the proxies, the calls and the soft labels of a
  state, and nothing else (`re-gen` set back, `rew`).
* **`VwN.then`**: two calls in a row toward a goal with a need, the second from a state with the view of the
  state the first handed back.
* **`VwF.then`**: a call toward a flat goal, then a call toward what it handed back.
* `VwN.same` (a step that changes no block), `VwF.base` (the base state with `re-gen` set forward).
* `PostN0.entL`, `PostN0.softWas`, `PostN0.regsL`: the three facts of the first call that `VwN.then` takes, read
  off the law; `Post.entL`, `Post.regsL` for `VwF.then`.
* **`PostN0.vwThen`**, **`Post.vwThen`**: the two compositions as the sites use them.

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
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- The view reads the blocks, the proxies, the calls and the soft labels of a state, and nothing else. -/
theorem viewE_eq {ents : List (LazyEnt LS)} {s s' : GenSf TM} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) : viewE ents s' = viewE ents s :=
  viewE_congr hbl hso hsp (fun k b _ => ⟨fun x _ => by rw [hc], fun p _ x _ => by rw [hc], fun x _ => by rw [hc]⟩)

/-- (SRC-ND) beside a state reads its calls and its proxies. -/
theorem SrcNDv.eq {G : BG} {s s' : GenSf TM} (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (h : SrcNDv G s) : SrcNDv G s' := by
  intro o c hc' q hq
  rw [hso] at hc'
  rw [hc]
  exact h o c hc' q hq

/-- **Two calls in a row toward a goal with a need**: the first from `sa` to `s1` toward `[laz th]`, handing back
`nq`; the second from `s1'` (the state `s1`, or `s1` with `re-gen` set back) toward `nq`, handing back `nex`. -/
theorem VwN.then {sa s1 s1' sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nq nex : NextL LS}
    (h1 : VwN sa s1 laz th nq) (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : sa.g.bo ≤ s1'.g.bo) (hre : sa.g.re ≤ s1'.g.re)
    (hent : ∀ q ∈ nq.laz.ents, sa.g.bo ≤ q.o ∨ ∃ e ∈ laz.ents, e.o = q.o)
    (hwas : ∀ l, l < sa.g.bo → (HoonMap.get s1.sofp l).isSome = true → (HoonMap.get sa.sofp l).isSome = true)
    (hregs : ∀ r ∈ lazyRegs nq.laz, sa.g.re ≤ r ∨ r ∈ lazyRegs laz) : VwN sa sb laz th nex := by
  have hF1 : ∀ F, FlightOK sa F → FlightOK s1' F := fun F hF => hF.le hbo
  have hA1 : ∀ F, FlightOK sa F → FlightApart sa laz F → FlightApart s1' nq.laz F := fun F hF hA => by
    have h := FlightApart.keep (sb := s1) (nex := nq) hA hF hent hwas
    intro q hq hs
    rw [hsp] at hs
    exact h q hq hs
  have hV : ∀ ents, viewE ents s1' = viewE ents s1 := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_, fun F hF hA hFr h0 => ?_⟩
  · have b := h2.live F (hF1 F hF) (hA1 F hF hA)
    rw [hV] at b
    exact (h1.live F hF hA).then b
  · obtain ⟨a1, a2⟩ := h1.arg F X hF hA hFr hX hND hNS
    refine h2.arg F X (hF1 F hF) (hA1 F hF hA) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, fun hm => ?_⟩) (by rw [hV]; exact a1) (by rw [hV]; exact a2)
    rcases hregs r hm with h | h
    · have := (hX r hr).1
      omega
    · exact (hX r hr).2 h
  · have a := h1.src F hF hA hFr h0
    refine h2.src F (hF1 F hF) (hA1 F hF hA) (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr).1 hre,
      fun hm => ?_⟩) (by rw [hV]; exact SrcNDv.eq hc hso a)
    rcases hregs r hm with h | h
    · have := (hFr e he r hr).1
      omega
    · exact (hFr e he r hr).2 h

/-- **A call toward a flat goal with the heads `H`, then a call toward what it handed back.** -/
theorem VwF.then {sa s1 s1' sb : GenSf TM} {H : List Nat} {nq nex : NextL LS}
    (h1 : VwF sa s1 H nq) (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : sa.g.bo ≤ s1'.g.bo) (hre : sa.g.re ≤ s1'.g.re)
    (hent : ∀ q ∈ nq.laz.ents, sa.g.bo ≤ q.o) (hregs : ∀ r ∈ lazyRegs nq.laz, sa.g.re ≤ r) :
    VwF sa sb H nex := by
  have hF1 : ∀ F, FlightOK sa F → FlightOK s1' F := fun F hF => hF.le hbo
  have hA1 : ∀ F, FlightOK sa F → FlightApart s1' nq.laz F := fun F hF q hq _ e he heq => by
    have := hF e he
    have := hent q hq
    omega
  have hV : ∀ ents, viewE ents s1' = viewE ents s1 := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F hF => ?_, fun F X hF hFr hX hND hNS => ?_, fun F hF hFr h0 => ?_⟩
  · have b := h2.live F (hF1 F hF) (hA1 F hF)
    rw [hV] at b
    exact (h1.live F hF).then b
  · obtain ⟨a1, a2⟩ := h1.arg F X hF hFr hX hND hNS
    exact h2.arg F X (hF1 F hF) (hA1 F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr) hre, fun hm => by
        have := hregs r hm
        have := hX r hr
        omega⟩) (by rw [hV]; exact a1) (by rw [hV]; exact a2)
  · have a := h1.src F hF hFr h0
    exact h2.src F (hF1 F hF) (hA1 F hF) (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr) hre, fun hm => by
        have := hregs r hm
        have := hFr e he r hr
        omega⟩) (by rw [hV]; exact SrcNDv.eq hc hso a)

/-- **A step that leaves the blocks, the proxies, the calls and the soft labels as they are hands the goal back**
(`PostN.same`): the view is the same. -/
theorem VwN.same {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) : VwN s s' laz th ⟨laz, th⟩ := by
  have hV : ∀ ents, viewE ents s' = viewE ents s := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F _ _ => LiveRel.sameView (hV _) (fun _ h => h) (fun _ h => h),
    fun F X _ _ _ _ hND hNS => ?_, fun F _ _ _ h0 => ?_⟩
  · show ArgND (viewE (laz.ents ++ F) s') ∧ ArgNS (viewE (laz.ents ++ F) s') th.there _
    rw [hV]
    exact ⟨hND, hNS⟩
  · show SrcNDv (viewE (laz.ents ++ F) s') s'
    rw [hV]
    exact SrcNDv.eq hc hso h0

/-- **The flat clauses from a base state with the same view** (`re-gen` set forward before the call). -/
theorem VwF.base {sa sa' sb : GenSf TM} {H : List Nat} {nex : NextL LS} (h : VwF sa' sb H nex)
    (hbl : sa'.g.blocks = sa.g.blocks) (hc : sa'.g.cond = sa.g.cond) (hso : sa'.soft = sa.soft)
    (hsp : sa'.sofp = sa.sofp) (hbo : sa'.g.bo = sa.g.bo) (hre : sa.g.re ≤ sa'.g.re) : VwF sa sb H nex := by
  have hV : ∀ ents, viewE ents sa' = viewE ents sa := fun ents => viewE_eq hbl hc hso hsp
  have hF' : ∀ F, FlightOK sa F → FlightOK sa' F := fun F hF e he => by rw [hbo]; exact hF e he
  refine ⟨fun F hF => ?_, fun F X hF hFr hX hND hNS => ?_, fun F hF hFr h0 => ?_⟩
  · have a := h.live F (hF' F hF)
    rw [hV] at a
    exact a
  · exact h.arg F X (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => Nat.lt_of_lt_of_le (hX r hr) hre) (by rw [hV]; exact hND)
      (fun x hx => by rw [hV]; exact hNS x hx)
  · exact h.src F (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (by rw [hV]; exact SrcNDv.eq hc hso h0)

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Total (VwN VwF VwTodo)

/-- The entries of the need handed back, as a list of entries: at new labels or at labels of the goal's. -/
theorem PostN0.entL {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (P : PostN0 sa sb laz th region nex) : ∀ q ∈ nex.laz.ents, sa.g.bo ≤ q.o ∨ ∃ e ∈ laz.ents, e.o = q.o := by
  intro q hq
  rcases (P.ent ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1 with h | ⟨e, he, heo⟩
  · exact Or.inl h
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact Or.inr ⟨e0, he0, heo⟩

/-- An old label that is soft behind a call was soft before it. -/
theorem PostN0.softWas {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (P : PostN0 sa sb laz th region nex) (hG : GoalN sa laz th) :
    ∀ l, l < sa.g.bo → (HoonMap.get sb.sofp l).isSome = true → (HoonMap.get sa.sofp l).isSome = true := by
  intro l hl h
  by_cases he : ∃ q ∈ entries (A 0) laz whole, q.o = l
  · obtain ⟨q, hq, rfl⟩ := he
    rcases hG.ent q hq with ⟨hb, _⟩ | hs
    · cases hbb : HoonMap.get (unpM sa.g) q.o with
      | none => rw [hbb] at hb; cases hb
      | some b =>
        obtain ⟨b', hb', _⟩ := P.keep q.o b hbb
        rw [P.ok.not_label (by rw [hb']; rfl)] at h
        cases h
    · exact hs
  · rw [P.sofp_old l hl (fun q hq e => he ⟨q, hq, e⟩)] at h
    exact h

/-- **Two calls in a row toward a goal with a need, as a site pays them**: `Pq` from `sa` to `s1`, then a call
from `s1'` (`s1`, or `s1` with `re-gen` set back) toward what `Pq` handed back. -/
theorem PostN0.vwThen {sa s1 s1' sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq nex : NextL LS}
    (Pq : PostN0 sa s1 laz th region nq) (hG : GoalN sa laz th) (h1 : VwN sa s1 laz th nq)
    (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : s1'.g.bo = s1.g.bo) (hre : sa.g.re ≤ s1'.g.re) : VwN sa sb laz th nex :=
  h1.then h2 hbl hc hso hsp (by rw [hbo]; exact Pq.bo_le) hre Pq.entL (Pq.softWas hG)
    (fun r hr => (Pq.regs r hr).1)

/-- **A call toward a flat goal, then a call toward what it handed back, as a site pays them.** -/
theorem Post.vwThen {sa s1 s1' sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nq nex : NextL LS}
    {H : List Nat} (Pq : Post sa s1 goal region nq) (h1 : VwF sa s1 H nq) (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : s1'.g.bo = s1.g.bo) (hre : sa.g.re ≤ s1'.g.re) : VwF sa sb H nex :=
  h1.then h2 hbl hc hso hsp (by rw [hbo]; exact Pq.bo_le) hre
    (fun q hq => (Pq.ent ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1)
    (fun r hr => (Pq.regs r hr).1)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.Total.VwN.then
#print axioms Formalization.SkaModel.Total.VwF.then
#print axioms Formalization.SkaModel.Total.VwN.same
#print axioms Formalization.SkaModel.Total.VwF.base
#print axioms Formalization.SkaModel.RunSpec.PostN0.vwThen
#print axioms Formalization.SkaModel.RunSpec.Post.vwThen
