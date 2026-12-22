import lemmas.Total.RetSix

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetSix.lean` (track TOT, run five). -/

open Formalization.SkaModel.Total

#print axioms GoalOK.remap
#print axioms GoalOK.bound
#print axioms GoalOK.side
#print axioms GoalOK.merge
#print axioms six_np
#print axioms runKeeps_n6_of
#check @GoalOK.side
#check @GoalOK.merge
#check @six_np
#check @runKeeps_n6_of
