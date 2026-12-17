import checks.Mod.Decode
import checks.Ska.SccLoopHintNeverData

/-! Track MOD: the model of the compile of one function at `%done` against every record of the set `HintNeverData`
(`doneOk` of `checks/Mod/Decode.lean`: 16 items a record, the straight of `(finish ~)` among them). -/

namespace Formalization.SkaModel.Mod.DoneNever

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

#guard HintNeverData.regs.length = 66
#guard diffs (tabOf HintNeverData.codes) HintNeverData.regs = []

end Formalization.SkaModel.Mod.DoneNever
