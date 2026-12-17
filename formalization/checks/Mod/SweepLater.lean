import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeLaterData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeLaterData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepLater

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeLaterData.recs.length = 118
#guard diffsS id ShapeLaterData.codes ShapeLaterData.recs = []

end Formalization.SkaModel.Mod.SweepLater
