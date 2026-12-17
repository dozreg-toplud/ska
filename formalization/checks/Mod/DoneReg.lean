import checks.Mod.Decode
import lemmas.Ska.SccLoopHintRegData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintRegData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneReg

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintRegData.regs.length = 257
#guard diffs (tabOf HintRegData.codes) HintRegData.regs = []

end Formalization.SkaModel.Mod.DoneReg
