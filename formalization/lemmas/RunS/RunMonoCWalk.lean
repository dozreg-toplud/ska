import lemmas.RunS.RunMedeWalk
import lemmas.RunS.RunSoftWalk
import lemmas.RunS.RunMonoC

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The laws of the walk and the texts (K), (M) (track RN1, run forty-six, 2026-12-23)

A law of the walk (`Wk` of `RunMede.lean`, `WkS` of `RunSoftWalk.lean`, `WkM` of `RunMedeWalk.lean`) puts ops in
front of blocks.  The ops at a block are guarded among themselves (the clause (CEL) of `Wk` / `WkS`, track W;
`FrontCel` for `WkM`), and ops are put only at the block of a request (`nil`).  So:

* `Wk.celKeep`, `WkS.celKeep`, `WkM.celKeep`: (K) across the walk, with no hypothesis on the requests.
* `Wk.monoC`, `WkS.monoC`, `WkM.monoC`: (M) across the walk, when the block of every request is guarded ((G): the
  requests of a walk are at the target of the goal and at the entries of its need).
* `WkS.softNone`, `WkM.softNone`: a walk that records at soft calls does not empty `soft.gen`.

No edit of a file of the law: the pass (P2) reads these at the sites of `BlkShape.wk`, `BlkShape.wkS` and of
`WkM.blkCel`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A label that holds a request of `L`, when the requests of `L` at it are not none. -/
private theorem req_at {L : List Req} {o : Nat} (hf : L.filter (·.o == o) ≠ []) : ∃ q ∈ L, q.o = o := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hf
  obtain ⟨hqL, hqo⟩ := List.mem_filter.1 hq
  exact ⟨q, hqL, by simpa using hqo⟩

/-! ## 1. `Wk` -/

/-- **(K) across a law of the walk.** -/
theorem Wk.celKeep {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (eb : s'.g.blocks = g'.blocks) : CelKeep s s' :=
  CelKeep.prep (K := K) (fun o => by rw [eb]; exact w.prep.blocks o) w.cel.1

/-- **(M) across a law of the walk**, when the block of every request is guarded. -/
theorem Wk.monoC {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (hok : StOK s) (h : MonoC s)
    (eb : s'.g.blocks = g'.blocks) (ec : s'.g.cond = g'.cond) (hL : ∀ q ∈ L, CelLab s q.o) : MonoC s' := by
  refine h.prep (K := K) (fun o b r hb hr hn => ?_) (fun o => by rw [eb]; exact w.prep.blocks o) fun o b hb => ?_
  · rw [ec, w.cond_old r (hok.uses o b hb r (List.mem_append_left _ hr))]
    exact hn
  · by_cases hf : L.filter (·.o == o) = []
    · exact Or.inl (w.nil o hf)
    · obtain ⟨q, hqL, hqo⟩ := req_at hf
      have hc := hL q hqL
      rw [hqo] at hc
      exact Or.inr ⟨w.cel.1 o (by rw [hb]; rfl), hc b hb⟩

/-! ## 2. `WkS` -/

/-- A walk that records at soft calls keeps the keys of `soft.gen`. -/
theorem WkS.softNone {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R)
    (hs : ∀ t, HoonMap.get s'.soft t = none) : ∀ t, HoonMap.get s.soft t = none := by
  intro t
  have := w.soft t
  rw [hs t] at this
  cases h0 : HoonMap.get s.soft t with
  | none => rfl
  | some e => rw [h0] at this; cases this

/-- **(K) across a law of the walk with soft labels.** -/
theorem WkS.celKeep {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) {s2 : GenSf TM}
    (eb : s2.g.blocks = s'.g.blocks) : CelKeep s s2 :=
  CelKeep.prep (K := K) (fun o => by rw [eb]; exact w.prep.blocks o) w.cel.1

/-- **(M) across a law of the walk with soft labels**, when the block of every request is guarded (a request at a
soft label is at no block: `CelLab.of_sofp`). -/
theorem WkS.monoC {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hok : StOK s) (h : MonoC s)
    {s2 : GenSf TM} (eb : s2.g.blocks = s'.g.blocks) (ec : s2.g.cond = s'.g.cond)
    (hL : ∀ q ∈ L, CelLab s q.o) : MonoC s2 := by
  refine h.prep (K := K) (fun o b r hb hr hn => ?_) (fun o => by rw [eb]; exact w.prep.blocks o) fun o b hb => ?_
  · rw [ec, w.cond_old r (hok.uses o b hb r (List.mem_append_left _ hr))]
    exact hn
  · by_cases hf : L.filter (·.o == o) = []
    · exact Or.inl (w.nil o hf)
    · obtain ⟨q, hqL, hqo⟩ := req_at hf
      have hc := hL q hqL
      rw [hqo] at hc
      exact Or.inr ⟨w.cel.1 o (by rw [hb]; rfl), hc b hb⟩

/-! ## 3. `WkM` -/

/-- The walk of `+mede` keeps the keys of `soft.gen`. -/
theorem WkM.softNone {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R)
    (hs : ∀ t, HoonMap.get s'.soft t = Option.none) : ∀ t, HoonMap.get s.soft t = Option.none := by
  intro t
  have := w.soft t
  rw [hs t] at this
  cases h0 : HoonMap.get s.soft t with
  | none => rfl
  | some e => rw [h0] at this; cases this

/-- **(K) across the walk of `+mede`**, with the frame of the ops (`FrontCel`, track W: `medeWalkS_front`). -/
theorem WkM.celKeep {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R)
    (hf : FrontCel s.g s'.g) : CelKeep s s' :=
  CelKeep.prep (K := K) (fun o => w.prep.blocks o) (hf.opsCel w.prep rfl)

/-- **(M) across the walk of `+mede`** from a state with no soft call open, when the block of every request is
guarded: with no soft call there is no soft label (`StOK.sofp`), so a block that holds no request is untouched. -/
theorem WkM.monoC {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R) (hok : StOK s)
    (hs : ∀ t, HoonMap.get s.soft t = Option.none) (h : MonoC s) (hf : FrontCel s.g s'.g)
    (hL : ∀ q ∈ L, CelLab s q.o) : MonoC s' := by
  refine h.prep (K := K) (fun o b r hb hr hn => ?_) (fun o => w.prep.blocks o) fun o b hb => ?_
  · rw [w.cond]
    exact hn
  · by_cases hx : ∃ q ∈ L, q.o = o
    · obtain ⟨q, hqL, hqo⟩ := hx
      have hc := hL q hqL
      rw [hqo] at hc
      exact Or.inr ⟨hf.opsCel w.prep rfl o (by rw [hb]; rfl), hc b hb⟩
    · refine Or.inl (w.nil o fun q hq => ⟨fun e => hx ⟨q, hq, e⟩, fun p hp => ?_⟩)
      have := hok.sofp q.o p hp
      rw [hs p.o] at this
      cases this

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Wk.celKeep
#print axioms Formalization.SkaModel.RunSpec.Wk.monoC
#print axioms Formalization.SkaModel.RunSpec.WkS.softNone
#print axioms Formalization.SkaModel.RunSpec.WkS.celKeep
#print axioms Formalization.SkaModel.RunSpec.WkS.monoC
#print axioms Formalization.SkaModel.RunSpec.WkM.softNone
#print axioms Formalization.SkaModel.RunSpec.WkM.celKeep
#print axioms Formalization.SkaModel.RunSpec.WkM.monoC
