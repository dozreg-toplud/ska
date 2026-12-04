import lemmas.Glue.PokeLeaf17
import lemmas.Glue.GateTableLeaves

/-!
# The top theorem with the analysis poke discharged (coordinator, 2026-12-01)

`full17_inst` (`Glue/Instance17.lean`) takes the poke leaf `hSj : SpJetReach envP jetP`.  Since
P17 that leaf is a theorem with no hypothesis (`Glue/PokeLeaf17.lean`: `spJetReach_of` from
`AnaRegsGood envP`, which is `anaRegsGood_of_fast envP rfl regFast_keeps_ok`).  `PokeLeaf17.lean`
imports `Instance17.lean`, so the leaf is passed here, in a file above both.

`full17_top` is the current top theorem: `Ska.Full` from six hypotheses, none of them about
`+ska-poke` (the analysis, `+bake-graph`, the gate `jetted`, the jets tail, `+register-fast`).
LEDGER section 10 has what each says.

Coordinator, 2026-12-04: the hypothesis `hG : GateRest8All flagsOf OptTotal (UnaryRun ArP)` is no
longer taken.  Since track N7 the record is asked only at the pairs of `UnaryRun ArP`, and there
`hT.env` asks the same record (`gateRest8All_of_finTab`, `Glue/GateTableLeaves.lean`), so `hG` was
a second copy of a part of `hT`.  Nothing is proved by this: the gate record still stands, under
`hT` (its named leaves: `gateRest8All_of_leaves`).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan

/-- **`Ska.Full` with the analysis poke proved**: `full17_inst` at the poke leaf of P17. -/
theorem full17_top (T : FinTab) (F : FinData) {FM : MonoClassH} {FN : NaryClass}
    (hD : DireParts ArP)
    (hO : OptRing ArP) (hQ : SndFrame ArP inlP) (hK : ClassLeavesH CSet libP FM FN)
    (hA : CalleeNeedsAlloc (UnaryRun ArP))
    (hT : FinTabOK T F FM FN (TabReach ArP)) : Ska.Full :=
  full17_inst T F (spJetReach_of (anaRegsGood_of_fast envP rfl regFast_keeps_ok)) hD (gateRest8All_of_finTab hT) hO hQ hK hA hT

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#print axioms Glue.full17_top
open Formalization SkaModel Glue in
#check @Glue.full17_top
