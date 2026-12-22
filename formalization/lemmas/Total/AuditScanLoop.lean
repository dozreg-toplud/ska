import lemmas.Total.ScanLoop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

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
#print newSeeks
#print jetX
#print regX
#check @get_sccStepT
#check @get_sccLoopT

#print axioms get_sccStepT
#print axioms get_sccLoopT
