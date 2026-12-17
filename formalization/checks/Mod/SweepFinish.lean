import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeFinishData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeFinishData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepFinish

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeFinishData.recs.length = 72
#guard diffsS id ShapeFinishData.codes ShapeFinishData.recs = []

end Formalization.SkaModel.Mod.SweepFinish
