import lemmas.Total.RetMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axiom audit of `lemmas/Total/RetMono.lean` (track TOT, run eleven), and the statements. -/

open Formalization.SkaModel.Total

#print axioms runLCS2_step
#print axioms StepKeeps.run
#print axioms runMS_keeps
#print axioms monoStep_cons
#print axioms monoStep_n6
#print axioms monoStep_n2i
#print axioms monoStep_meanK
#print axioms monoStep_meanD
#print axioms monoTryLoop_ret
#print axioms monoBlocksR_ret
#print axioms monoKeeps_n2d
#print axioms monoKeeps_mean
#print axioms Called.toM
#print axioms runKeepsM_of
#print axioms runBodyM_ret
#print axioms runBodyM_ret_inst
#check @runKeepsM_of
#check @runBodyM_ret
#check @runBodyM_ret_inst
#check @monoKeeps_n2d
#check @monoBlocksR_ret
