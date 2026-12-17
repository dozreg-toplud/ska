import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeSoftData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeSoftData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepSoft

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeSoftData.recs.length = 291
#guard diffsS id ShapeSoftData.codes ShapeSoftData.recs = []

end Formalization.SkaModel.Mod.SweepSoft
