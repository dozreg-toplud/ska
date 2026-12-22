import lemmas.Total.Plan

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/Plan.lean` (track TOT, run fourteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print asksOf
#print asksU
#print AskRank
#print plan
#print planU
#print SccOK
#check @plan_order
#check @compileAll_ret'
#check @compilePlan_ret
#check @compileUnaryAll_ret

#print axioms mem_asksOf
#print axioms asksOf_mem
#print axioms mem_asksU
#print axioms asksU_mem
#print axioms plan_last
#print axioms plan_mem
#print axioms listOrder_cons
#print axioms listOrder_append
#print axioms listOrder_flatMap
#print axioms plan_order
#print axioms compileAll_ret'
#print axioms needB_sub_callB
#print axioms asksOf_code
#print axioms plan_code
#print axioms compilePlan_ret
#print axioms compileUnaryAll_ret
