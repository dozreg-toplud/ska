import lemmas.Total.ScanLoop

/-! Audit of `lemmas/Total/ScanLoop.lean` (track TOT, run sixteen): the model and its statements. -/

open Formalization.SkaModel.Total

#print JX
#print newCodeOf
#print newJug
#print newGraph
#print newSccs
#print sccStepT
#print sccLoopT
#print scanX
#print scanArmX
#check @scanArmX_eq
#check @get_sccStepT
#check @get_sccLoopT

#print axioms scanArmX_eq
#print axioms get_sccStepT
#print axioms get_sccLoopT
