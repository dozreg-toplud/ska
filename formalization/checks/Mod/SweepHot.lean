import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeHotData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeHotData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepHot

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeHotData.recs.length = 24
#guard diffsS id ShapeHotData.codes ShapeHotData.recs = []

end Formalization.SkaModel.Mod.SweepHot
