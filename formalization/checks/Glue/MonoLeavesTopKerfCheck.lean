import checks.Glue.MonoLeavesPoisAnnCheck
import checks.Glue.MonoLeavesGuardCheck

/-! # `TopKerfA nn` at the members where `+sect` threads, EXECUTED (track H6, 2026-12-09, TEST ONLY)

`TopKerfA S Map nn R C` (`Glue/GuardCallsTop.lean`) asks, at the state the top `+kerf` leaves, an
annotation `K` with `InvA nn K` and a start block without annotation; since track H6 the clause "no jump
passes `~`" (`BlocksOKA.noNone`) is asked only at `nn = true`.  `MonoLeavesGuardCheck.invAB nn` decides
it (the greatest annotation), `tallyA nn` counts `[states, no code, no annotation]`.  The states are
`lcmAtA` (`runLCM envD`, which is `runLCH` on these hint-free nomms, `runLCH_eq`).

RESULTS: at `nm1` (H4's witness) and at the three families of `MonoLeavesPoisAnnCheck` (`famA` 384,
`famD` 216, `famE` 192 nomms), `nn = true` fails exactly where `+sect` threads (1; 384, 210, 192), and at
`nn = false` an annotation EXISTS at EVERY one: `TopKerfA false` holds there. -/

namespace Formalization.SkaModel.Glue.MonoLeavesTopKerfCheck

open Formalization.SkaModel Formalization.SkaModel.Glue.MonoLeavesGuardCheck

/-- `(tallyA true, tallyA false)` of the states of a list of nomms, each run once. -/
def both (nms : List Nomm) : List Nat × List Nat :=
  let rs := nms.map lcmAtA
  (tallyA true rs, tallyA false rs)

end Formalization.SkaModel.Glue.MonoLeavesTopKerfCheck

open Formalization.SkaModel.Glue.MonoLeavesTopKerfCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck

#guard both [nm1] == ([1, 0, 1], [1, 0, 0])
#guard both famA == ([384, 0, 384], [384, 0, 0])
#guard both famD == ([216, 0, 210], [216, 0, 0])
#guard both famE == ([192, 0, 192], [192, 0, 0])
