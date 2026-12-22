import lemmas.Total.Order

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/Order.lean` (track TOT, run fourteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print orderGo
#print ordMu
#print orderM
#print OrdInv
#check @orderGo_ret
#check @orderM_ret

#print axioms ordUnv_le
#print axioms ordUnv_visit
#print axioms orderGo_ret
#print axioms orderM_ret
