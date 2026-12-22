import lemmas.Total.PreGraph

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/PreGraph.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print Chain
#print Chased
#check @gInv_ren
#check @gLoc_ren
#check @chased_path
#check @chased_inv
#check @chased_loc

#print axioms gInv_ren
#print axioms gLoc_ren
#print axioms chased_path
#print axioms chased_inv
#print axioms chased_loc
