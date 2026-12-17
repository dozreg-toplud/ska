import checks.Mod.Decode
import checks.Ska.SccLoopHintMeanData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintMeanData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneMean

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintMeanData.regs.length = 55
#guard diffs (tabOf HintMeanData.codes) HintMeanData.regs = []

end Formalization.SkaModel.Mod.DoneMean
