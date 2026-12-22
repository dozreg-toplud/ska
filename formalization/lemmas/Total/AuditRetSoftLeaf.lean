import lemmas.Total.RetSoftLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

open Formalization.SkaModel.Total

#print axioms softFromEnt_ret
#print axioms softFrom_ret
#print axioms runLCS2_n0_ret
#print axioms runModel_soft_n0_ret
#check @softFrom_ret
#check @runLCS2_n0_ret
#check @runModel_soft_n0_ret
