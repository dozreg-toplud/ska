import checks.Mod.DecodeShape
import lemmas.Ska.SccLoopShapeData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `norm`). -/

namespace Formalization.SkaModel.Mod.SweepBase

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeData.recs.length = 109
#guard diffsS norm ShapeData.codes ShapeData.recs = []

end Formalization.SkaModel.Mod.SweepBase
