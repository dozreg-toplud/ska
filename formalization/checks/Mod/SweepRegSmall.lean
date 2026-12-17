import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeRegSmallData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeRegSmallData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepRegSmall

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeRegSmallData.recs.length = 438
#guard diffsS id ShapeRegSmallData.codes ShapeRegSmallData.recs = []

end Formalization.SkaModel.Mod.SweepRegSmall
