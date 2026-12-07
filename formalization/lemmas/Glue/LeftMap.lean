import lemmas.Glue.Linked17
import lemmas.Glue.OptRingUse

/-!
# The map of the other four hypotheses of the top: theorems that close a leaf (track T7, 2026-12-07)

Track T7 mapped `OptRing ArP`, `ClassLeavesH CSet libP FM FN`, `CalleeNeedsAlloc (UnaryRun ArP)` and
`LinkedLeft F FM FN` (the hypotheses of `Glue.full17_linked` other than `hD`) down to their leaves
(`reports-2026-12-07/track-T7.md`, section 3).  This file holds the leaves the map found to be
theorems with no statement of their own yet.  Nothing here edits `Glue/Linked17.lean`.

* `optPill_of_inFrag`: the field `optPill` of `LinkedLeft` from the field `inFrag` and the two
  totality fields `totalMono`, `totalNary` of the top's `hK : ClassLeavesH CSet libP FM FN`
  (K56 noted "NOT WIRED though proved: `hT.optPill` (from `refTotal_on`)"): the forms of the no-ring
  reference `ref0 (DOf tabOf)` are `finishLUCH` / `finishLFC` forms of class nomms
  (`refSideMOnH_refDH`), so they are in `OptTotal` (`refTotal_on`), where the pill's `+optimize`
  returns the model's `optimizeP` (`optP_optimizeP`).  So `LinkedLeft.optPill` is not a leaf of the
  top: it is `hK` and `inFrag`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

/-- **The field `optPill` of `LinkedLeft` is a THEOREM from the field `inFrag` and `hK`'s totality
fields** (track T7): on every form of the no-ring reference at a reached table the pill's
`+optimize` returns the noun of `ArP.optimize` of it. -/
theorem optPill_of_inFrag {FM : MonoClassH} {FN : NaryClass} (hK : ClassLeavesH CSet libP FM FN)
    (hF : InFragOnH CSet ArP libP (noRingD (DOf tabOf)) snP (refN ArP (refS (DOf tabOf))) FM FN
      fun long jets hot => TrOf (Rd17 ArP) long jets hot ∧ TabReach ArP long) :
    ∀ long jets hot b m s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      ref0 (DOf tabOf) long jets hot b m = some s →
      nock (C optBody (C s.toNoun optC)) optBody = some (ArP.optimize s).toNoun := by
  intro long jets hot b m s hX hI ht hs
  have hT := (refTotal_on (refSideMOnH_refDH hF) hK.totalMono hK.totalNary) long jets hot b m s hI ⟨ht, hX⟩ hs
  rw [← optP_eq]
  exact optP_optimizeP (optAnswers_of_total hT.2)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.optPill_of_inFrag
open Formalization SkaModel Glue in
#print axioms Glue.optPill_of_inFrag
