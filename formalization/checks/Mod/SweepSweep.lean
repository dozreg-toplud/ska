import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeSweepData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeSweepData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepSweep

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeSweepData.recs.length = 299
#guard diffsS id ShapeSweepData.codes ShapeSweepData.recs = []

end Formalization.SkaModel.Mod.SweepSweep
