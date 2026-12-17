import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeOrderData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeOrderData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepOrder

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeOrderData.recs.length = 30
#guard diffsS id ShapeOrderData.codes ShapeOrderData.recs = []

end Formalization.SkaModel.Mod.SweepOrder
