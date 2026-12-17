import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeMeanData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeMeanData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepMean

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeMeanData.recs.length = 75
#guard diffsS id ShapeMeanData.codes ShapeMeanData.recs = []

end Formalization.SkaModel.Mod.SweepMean
