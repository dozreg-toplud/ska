import checks.Mod.Decode
import checks.Ska.SccLoopHintZeroData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintZeroData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneZero

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintZeroData.regs.length = 204
#guard diffs (tabOf HintZeroData.codes) HintZeroData.regs = []

end Formalization.SkaModel.Mod.DoneZero
