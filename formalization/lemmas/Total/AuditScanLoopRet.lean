import lemmas.Total.ScanLoopRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/ScanLoopRet.lean` (track TOT, run sixteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @get_newCodeOf
#check @get_newJug
#check @mem_kids_new
#check @newSccs_ret
#check @scanTail_ret

#print axioms get_newCodeOf
#print axioms get_newJug
#print axioms mem_kids_new
#print axioms newSccs_ret
#print axioms scanTail_ret
