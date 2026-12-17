import checks.Mod.Decode
import checks.Ska.SccLoopHintFinishData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintFinishData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneFinish

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintFinishData.regs.length = 48
#guard diffs (tabOf HintFinishData.codes) HintFinishData.regs = []

end Formalization.SkaModel.Mod.DoneFinish
