import lemmas.Glue.PokeOnR
import lemmas.Glue.RefSideH
import lemmas.Compiler.OptRingLink
import lemmas.Ska.NoLtiStraight

/-!
# Statement (R) in the form the uses of `OptRing` read (tracks O1, O2, O3, 2026-12-05)

`OptRing Ar` is applied as `hO _ _ uniform uniform ringSameN : SameO Ar s s'`.  Statement (R)
(`optTotal_ring`, here since O3: it has to stand in front of its uses, `Glue/RefSideR.lean` on)
gives the same conclusion with NO hypothesis on the optimizer, from two facts of ONE side of the
pair: it is in `OptTotal` and it has no `%lti` end.

* `optTotal_ring`: statement (R) (track O1; `OptTotalRing`, `optTotalRing_holds` and
  `optTotal_ring_iff` stay in `Glue/PokeDireReach.lean`).
* `sameO_of_total`: the drop-in for a pair `(s, s')` (`Assemble16.unaryAtR_of` with the gate's
  straight as the total side, `RefSideR.contractR_of` with the reference form).
* `sameO_of_ref`: two straights each `RingSameN` to one third (`LeafStable.refR_sameO_of_ref0`).
* `RefTotalOn lib ref Tr`: every form of the reference `ref` at a `Tr` table has no `%lti` end and
  is in `OptTotal`; **`refTotal_on`**: it holds of a reference of the classes
  (`RefSideMOnH`: `finishLUCH` / `finishLFC` forms of class nomms) from the two totality leaves
  `totalMono`, `totalNary` and `Comp.finishLUCH_noLti`, `Comp.finishLFC_noLti`.

`hop : Ar.optimize = optimizeP` is `rfl` at `ArP` (`Glue/Instance17.lean`) and is the field
`optimize` of the route records (`Glue/Assemble13.lean`, `Assemble14.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

/-- A straight has uniform rings exactly when re-ringing by some ring function fixes its
blocks. -/
theorem ringUniform_iff_mr {s : Straight (TreapMap mugF)} :
    RingUniform s ↔ ∃ rg, Opt.MR rg s.blocks s.blocks :=
  ⟨fun ⟨rg, h⟩ => ⟨rg, Opt.mr_self_iff.2 h⟩, fun ⟨rg, h⟩ => ⟨rg, Opt.mr_self_iff.1 h⟩⟩

/-- **Statement (R)**: on two straights with uniform rings that are `RingSameN`, where the second
has no `%lti` end and is in `OptTotal`, the first is in `OptTotal`, the two outputs of the pill's
`+optimize` are `RingSameN`, and both outputs have uniform rings. -/
theorem optTotal_ring {s s' : Straight (TreapMap mugF)} (hu : RingUniform s) (hu' : RingUniform s')
    (hs : RingSameN s s') (hl : NoLti s'.blocks) (ht : OptTotal s') :
    OptTotal s ∧ RingSameN (optimizeP s) (optimizeP s') ∧ RingUniform (optimizeP s) ∧
      RingUniform (optimizeP s') := by
  obtain ⟨rg, h1⟩ := ringUniform_iff_mr.1 hu
  obtain ⟨rg', h2⟩ := ringUniform_iff_mr.1 hu'
  obtain ⟨t, r1, r2, r3, r4, r5⟩ := optTotal_ringSame h1 h2 hs.1 hs.2.1 hs.2.2 hl ht
  exact ⟨t, ⟨r1, r2, r3⟩, ringUniform_iff_mr.2 ⟨rg, r4⟩, ringUniform_iff_mr.2 ⟨rg', r5⟩⟩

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

/-- **The two facts (R) reads, of every form of a reference at the `Tr` tables**: no `%lti` end,
and the pill's `+optimize` returns on it as the model's. -/
def RefTotalOn (lib : Lib) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (Tr : LongB FinMap → Noun → Noun → Prop) :
    Prop :=
  ∀ long jets hot b m s, InvB lib long → Tr long jets hot → ref long jets hot b m = some s →
    NoLti s.blocks ∧ OptTotal s

/-- **A reference of the classes has them**: its forms are `finishLUCH` / `finishLFC` forms of
class nomms (`RefSideMOnH`), `+to-straight` makes no `%lti` end, and the totality is the two
leaves `totalMono`, `totalNary` of `ClassLeavesH` (the derivation inside `optRefH_on`). -/
theorem refTotal_on {S : Type} [Comp.HoonSet S] {Ar : ArmsP} {lib : Lib}
    {ref : Ref FinMap (TreapMap mugF) Noun Noun} {N : LongB FinMap → Noun → Noun → Needs}
    {D : CompData FinMap (TreapMap mugF) Noun Noun} {sn : LongB FinMap → SndT} {FM : MonoClassH} {FN : NaryClass}
    {Tr : LongB FinMap → Noun → Noun → Prop}
    (P : RefSideMOnH S Ar lib ref N D sn FM FN Tr) (hm : ∀ snd, OptTotalMonoH S snd (FM snd))
    (hn : OptTotalNary S FN) : RefTotalOn lib ref Tr := by
  intro long jets hot b m s hI hT hr
  cases m with
  | true =>
    obtain ⟨nm, hnm, hs⟩ := P.refMono long jets hot b s hI hT hr
    exact ⟨noLti_of_opt (Comp.finishLUCH_noLti hs),
      hm (sn long) _ _ _ nm s (P.inFragM long jets hot b nm hI hT hnm (by rw [hr]; rfl)) hs⟩
  | false =>
    obtain ⟨nm, nb, cape, data, hnb, hinl, hbl, hs⟩ := P.refNary long jets hot b s hI hT hr
    exact ⟨noLti_of_opt (Comp.finishLFC_noLti hs),
      hn _ _ _ _ _ nm _ s (P.inFragN long jets hot b nm cape data hI hT hinl hbl (by rw [hr]; rfl)) hs⟩

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.optTotal_ring
#check @Formalization.SkaModel.Glue.sameO_of_total
#check @Formalization.SkaModel.Glue.sameO_of_ref
#check @Formalization.SkaModel.Glue.RefTotalOn
#check @Formalization.SkaModel.Glue.refTotal_on
#print axioms Formalization.SkaModel.Glue.refTotal_on
#print axioms Formalization.SkaModel.Glue.sameO_of_ref
