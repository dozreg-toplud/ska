import lemmas.Total.ScanArmRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/ScanArmRet.lean` (track TOT, run sixteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @skaPokeB_ret
#check @bakeGraph_callsIn
#check @skaPokeB_callsIn
#check @skaPokeB_old
#check @skaPokeB_memo_rg
#check @scanArmX_ret
#check @scanArmX_keeps

#print axioms skaPokeB_ret
#print axioms bakeGraph_callsIn
#print axioms skaPokeB_callsIn
#print axioms skaPokeB_old
#print axioms skaPokeB_memo_rg
#print axioms scanArmX_ret
#print axioms scanArmX_keeps
