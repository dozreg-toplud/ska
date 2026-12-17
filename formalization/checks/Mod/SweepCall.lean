import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeCallData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeCallData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepCall

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeCallData.recs.length = 598
#guard diffsS id ShapeCallData.codes ShapeCallData.recs = []

end Formalization.SkaModel.Mod.SweepCall
