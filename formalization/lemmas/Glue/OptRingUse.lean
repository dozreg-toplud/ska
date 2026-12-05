import lemmas.Glue.LeafStable
import lemmas.Glue.PokeDireReach

/-!
# Statement (R) in the form the uses of `hO : OptRing` read (track O2, 2026-12-05)

`OptRing Ar` is applied as `hO _ _ uniform uniform ringSameN : SameO Ar s s'`.  Statement (R)
(`optTotal_ring`, `Glue/PokeDireReach.lean`) gives the same conclusion with NO hypothesis on the
optimizer, from two facts of ONE side of the pair: it is in `OptTotal` and it has no `%lti` end.

* `sameO_of_total`: the drop-in for a pair `(s, s')` (uses 1 and 2: `Assemble16.unaryAtR_of`,
  `RefSideR.contractR_of`, where `s'` is the reference form).
* `sameO_of_ref`: two straights each `RingSameN` to one third (use 3).
* `refR_sameO_of_total`: `LeafStable.refR_sameO_of_ref0` with `hO` replaced by the three facts
  of the `ref0` form.

`hop : Ar.optimize = optimizeP` is `rfl` at `ArP` (`Glue/Instance17.lean`) and is the field
`optimize` of the route records (`Glue/Assemble13.lean`, `Assemble14.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **(R) at a pair**: the conclusion of `OptRing` from totality and no `%lti` of the second. -/
theorem sameO_of_total {Ar : ArmsP} (hop : Ar.optimize = optimizeP) {s s' : Straight (TreapMap mugF)}
    (hu : RingUniform s) (hu' : RingUniform s') (hs : RingSameN s s') (hl : NoLti s'.blocks)
    (ht : OptTotal s') : SameO Ar s s' := by
  show RingSameN (Ar.optimize s) (Ar.optimize s')
  rw [hop]
  exact (optTotal_ring hu hu' hs hl ht).2.1

/-- **(R) through a third straight**: two straights `RingSameN` to one total straight. -/
theorem sameO_of_ref {Ar : ArmsP} (hop : Ar.optimize = optimizeP) {x x' s0 : Straight (TreapMap mugF)}
    (hu : RingUniform x) (hu' : RingUniform x') (h0 : RingUniform s0) (hs : RingSameN x s0)
    (hs' : RingSameN x' s0) (hl : NoLti s0.blocks) (ht : OptTotal s0) : SameO Ar x x' :=
  ringSameN_trans (sameO_of_total hop hu h0 hs hl ht) (ringSameN_symm (sameO_of_total hop hu' h0 hs' hl ht))

/-- **The transfer of `refR` from the facts of the `ref0` form** (use 3 without `hO`). -/
theorem refR_sameO_of_total {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun}
    (hop : Ar.optimize = optimizeP) {L L' : LongB FinMap} {j h j' h' : Noun} (hK : InvB libP L)
    (hK' : InvB libP L') {b : Bell} {m : Bool} (he : ref0 D L j h b m = ref0 D L' j' h' b m)
    {x : Straight (TreapMap mugF)} (hx : refR D L j h b m = some x)
    (h0 : ∀ s0, ref0 D L j h b m = some s0 → RingUniform s0 ∧ NoLti s0.blocks ∧ OptTotal s0) :
    ∃ x', refR D L' j' h' b m = some x' ∧ SameO Ar x x' := by
  obtain ⟨x', s0, e1, e0, hu, hu', hs, hs'⟩ := refR_some_of_ref0 hK hK' he hx
  obtain ⟨u0, l0, t0⟩ := h0 s0 e0
  exact ⟨x', e1, sameO_of_ref hop hu hu' u0 hs hs' l0 t0⟩

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.sameO_of_total
#check @Formalization.SkaModel.Glue.sameO_of_ref
#check @Formalization.SkaModel.Glue.refR_sameO_of_total
#print axioms Formalization.SkaModel.Glue.refR_sameO_of_total
