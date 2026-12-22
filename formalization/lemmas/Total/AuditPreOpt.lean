import lemmas.Total.PreOpt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/PreOpt.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print GInv
#print GLoc
#print preView
#print PreOpt
#print WalkPre
#check @gInv_map
#check @gLoc_map
#check @optOK_of_g

#print axioms gInv_map
#print axioms gLoc_map
#print axioms optOK_of_g
