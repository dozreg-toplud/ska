import checks.Mod.Decode
import checks.Ska.SccLoopHintMutualData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintMutualData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneMutual

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintMutualData.regs.length = 59
#guard diffs (tabOf HintMutualData.codes) HintMutualData.regs = []

end Formalization.SkaModel.Mod.DoneMutual
