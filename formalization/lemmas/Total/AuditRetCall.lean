import lemmas.Total.RetCall

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetCall.lean` (track TOT, run five). -/

open Formalization.SkaModel.Total

#print axioms allocRegs_ret
#print axioms softBond_keeps
#print axioms softBond_arg
#print axioms arg_copy
#print axioms runKeeps_mean
#print axioms sofOK_sofTest
#print axioms call_tail
#print axioms call_rest
#print axioms runKeeps_n2
#check @allocRegs_ret
#check @softBond_keeps
#check @runKeeps_mean
#check @sofOK_sofTest
#check @runKeeps_n2
