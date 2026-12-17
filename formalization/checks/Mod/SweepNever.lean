import checks.Mod.DecodeShape
import checks.Ska.SccLoopShapeNeverData

/-! Track MOD: the model of the compile of one function in a sweep against every record of the set `ShapeNeverData`
(`sweepOk` of `checks/Mod/DecodeShape.lean`: 14 items a record; the sets of the `laze` through `id`). -/

namespace Formalization.SkaModel.Mod.SweepNever

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard ShapeNeverData.recs.length = 96
#guard diffsS id ShapeNeverData.codes ShapeNeverData.recs = []

end Formalization.SkaModel.Mod.SweepNever
