import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeMutSoftData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeMutSoftData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepMutSoft

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeMutSoftData.recs.length = 204
#guard diffsS id ShapeMutSoftData.codes ShapeMutSoftData.recs = []

end Formalization.SkaModel.Mod.SweepMutSoft
