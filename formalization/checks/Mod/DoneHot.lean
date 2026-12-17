import checks.Mod.Decode
import checks.Ska.SccLoopHintHotData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintHotData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneHot

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintHotData.regs.length = 14
#guard diffs (tabOf HintHotData.codes) HintHotData.regs = []

end Formalization.SkaModel.Mod.DoneHot
