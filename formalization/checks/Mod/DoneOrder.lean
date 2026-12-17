import checks.Mod.Decode
import checks.Ska.SccLoopHintOrderData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintOrderData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneOrder

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintOrderData.regs.length = 18
#guard diffs (tabOf HintOrderData.codes) HintOrderData.regs = []

end Formalization.SkaModel.Mod.DoneOrder
