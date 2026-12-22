import lemmas.Total.RetSoftMede

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

open Formalization.SkaModel.Total

#print axioms sureRequireLook_lop_noLax
#print axioms medeLoopS_ret
#print axioms medeGateS_ret
#print axioms medeLS_ret
#print axioms runLCS2_n1_ret
#print axioms runModel_soft_n1_ret
#check @medeGateS_ret
#check @medeLS_ret
#check @runModel_soft_n1_ret
