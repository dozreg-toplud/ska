import checks.Glue.MonoLeavesPoisAnnCheck
import checks.Glue.MonoLeavesGuardCheck

/-! # `TopKerfA nn` at the members where `+sect` threads, EXECUTED (track H6, 2026-12-09, TEST ONLY)

`TopKerfA S Map nn R C` (`Glue/GuardCallsTop.lean`) asks, at the state the top `+kerf` leaves, an
annotation `K` with `InvA nn K` and a start block without annotation; since track H6 the clause "no jump
passes `~`" (`BlocksOKA.noNone`) is asked only at `nn = true`.  `MonoLeavesGuardCheck.invAB nn` decides
it (the greatest annotation), `tallyA nn` counts `[states, no code, no annotation]`.  The states are
those of `lcmAtA` (`runLCM envD`, which is `runLCH` on these hint-free nomms, `runLCH_eq`).

RESULTS: at `nm1` (H4's witness) and at the three families of `MonoLeavesPoisAnnCheck` (`famA` 384,
`famD` 216, `famE` 192 nomms), `nn = true` fails exactly where `+sect` threads (1; 384, 210, 192), and at
`nn = false` an annotation EXISTS at EVERY one: `TopKerfA false` holds there.

`PoisEnd` (`Glue/StraightRen.lean`): the same state, its start block moved to `0`, renamed by the final
pass's register map with NO chase (`renView`), has a poison certificate; `poisAnn_rename` carries it to the
finished code.  `stateOf` computes that view, `explore true` (`MonoLeavesPoisAnnCheck`) the least
certificate.  RESULTS (`[views, no view, a ~, certificate fails]`): at `nm1` and at all 792 nomms of the
three families the certificate EXISTS (a `~` at 1; 384, 210, 192), and on `nm1`'s view the
path-insensitive walk (`explore false`) fails, as at the finish. -/

namespace Formalization.SkaModel.Glue.MonoLeavesTopKerfCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Glue.MonoLeavesGuardCheck

/-- The state the top `+kerf` leaves (`runLCM envD true ~`, as `lcmAtA`): the blocks, the start label, `bo`, and
the view `renView` of `PoisEnd` (start block moved to `0`, blocks renamed by the final pass's map, no chase). -/
def stateOf (nm : Nomm) : Option ((List (Nat × Blob) × Nat × Nat) × Option (List (Nat × Blob))) :=
  (runLCM (S := LS) (Map := FM) envD true Option.none nm CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).map fun ((o, sub), g2) =>
      ((Raw.blocksOf g2.blocks, o, g2.bo), (HoonMap.get g2.blocks o).map fun start =>
        let bs := HoonMap.put (HoonMap.del g2.blocks o) 0 start
        let f := proxRen g2.cond (hasProxies g2.cond) (renReg sub 1)
        (Raw.blocksOf bs).map fun (k, b) => (k, renBlob f b))

open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck in
/-- `(tallyA true, tallyA false, [views, no view, a ~, certificate fails])` of a list of nomms, each run once. -/
def tallyAll (nms : List Nomm) : List Nat × List Nat × List Nat :=
  let rs := nms.map stateOf
  let st := rs.map fun r => r.map (·.1)
  let vs := (rs.filterMap id).map (·.2)
  let qs := vs.filterMap id
  (tallyA true st, tallyA false st, [vs.length, vs.countP (·.isNone), qs.countP MonoLeavesPoisAnnCheck.poisonL,
    qs.countP fun bl => !(explore true bl 0).2.1.isEmpty])

end Formalization.SkaModel.Glue.MonoLeavesTopKerfCheck

open Formalization.SkaModel.Glue.MonoLeavesTopKerfCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck

#guard tallyAll [nm1] == ([1, 0, 1], [1, 0, 0], [1, 0, 1, 0])
#guard tallyAll famA == ([384, 0, 384], [384, 0, 0], [384, 0, 384, 0])
#guard tallyAll famD == ([216, 0, 210], [216, 0, 0], [216, 0, 210, 0])
#guard tallyAll famE == ([192, 0, 192], [192, 0, 0], [192, 0, 192, 0])
-- not vacuous: on the view of `nm1` the path-insensitive walk (`explore false`) fails.
#guard ((stateOf nm1).bind (·.2)).map (fun bl => (explore false bl 0).2.1.isEmpty) == some false
