import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeZeroData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeZeroData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepZero

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeZeroData.recs.length = 318
#guard diffsS id ShapeZeroData.codes ShapeZeroData.recs = []

end Formalization.SkaModel.Mod.SweepZero
