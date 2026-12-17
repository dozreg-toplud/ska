import checks.Mod.Decode
import checks.Ska.SccLoopHintMutSoftData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintMutSoftData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneMutSoft

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintMutSoftData.regs.length = 101
#guard diffs (tabOf HintMutSoftData.codes) HintMutSoftData.regs = []

end Formalization.SkaModel.Mod.DoneMutSoft
