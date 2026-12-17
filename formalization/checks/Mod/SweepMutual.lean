import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeMutualData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeMutualData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepMutual

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeMutualData.recs.length = 110
#guard diffsS id ShapeMutualData.codes ShapeMutualData.recs = []

end Formalization.SkaModel.Mod.SweepMutual
