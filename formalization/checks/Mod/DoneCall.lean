import checks.Mod.Decode
import checks.Ska.SccLoopHintCallData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintCallData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneCall

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintCallData.regs.length = 425
#guard diffs (tabOf HintCallData.codes) HintCallData.regs = []

end Formalization.SkaModel.Mod.DoneCall
