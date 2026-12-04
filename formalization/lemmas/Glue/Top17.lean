import lemmas.Glue.PokeLeaf17

/-!
# The top theorem with the analysis poke discharged (coordinator, 2026-12-01)

`full17_inst` (`Glue/Instance17.lean`) takes the poke leaf `hSj : SpJetReach envP jetP`.  Since
P17 that leaf is a theorem with no hypothesis (`Glue/PokeLeaf17.lean`: `spJetReach_of` from
`AnaRegsGood envP`, which is `anaRegsGood_of_fast envP rfl regFast_keeps_ok`).  `PokeLeaf17.lean`
imports `Instance17.lean`, so the leaf is passed here, in a file above both.

`full17_top` is the current top theorem: `Ska.Full` from seven hypotheses, none of them about
`+ska-poke` (the analysis, `+bake-graph`, the gate `jetted`, the jets tail, `+register-fast`).
LEDGER section 10 has what each of the seven says.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan

/-- **`Ska.Full` with the analysis poke proved**: `full17_inst` at the poke leaf of P17. -/
theorem full17_top (T : FinTab) (F : FinData) {FM : MonoClassH} {FN : NaryClass}
    (hD : DireParts ArP)
    (hG : GateRest8All flagsOf OptTotal (UnaryRun ArP))
    (hO : OptRing ArP) (hQ : SndFrame ArP inlP) (hK : ClassLeavesH CSet libP FM FN)
    (hA : CalleeNeedsAlloc (UnaryRunAt ArP))
    (hT : FinTabOK T F FM FN (TabReach ArP)) : Ska.Full :=
  full17_inst T F (spJetReach_of (anaRegsGood_of_fast envP rfl regFast_keeps_ok)) hD hG hO hQ hK hA hT

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#print axioms Glue.full17_top
