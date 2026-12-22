import lemmas.Total.DrvFinal

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/DrvFinal.lean` (track TOT, run thirteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @hinted_of
#check @called_of
#check @sofOK_envOf
#check @NaryOK
#check @finalStatics
#print SoftRet
#check @doneMember_ret
#check @final_ret
#check @compileScc_ret
#print ListOrder
#check @compileAll_ret

#print axioms snormO_shapeOK
#print axioms hinted_of
#print axioms called_of
#print axioms sofOK_envOf
#print axioms finalStatics
#print axioms doneMember_ret
#print axioms finalFold_ret
#print axioms get_append
#print axioms final_ret
#print axioms compileScc_ret
#print axioms ListOrder.mono
#print axioms compileAll_ret

#check @compileUnary_ret
#print axioms calledM_of
#print axioms get_cached
#print axioms get_map
#print axioms compileUnary_ret
