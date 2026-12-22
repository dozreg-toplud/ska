import lemmas.Total.RetInd

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetInd.lean` (track TOT, run four), and the statements owed. -/

open Formalization.SkaModel.Total

#print axioms runKeeps_of
#print axioms runKeeps_all
#check @runKeeps_all
#check @runKeeps_n10
#check @lerfOK
#print Axis10
#print Called
#check @runKeeps_of
#check @runKeeps_cons
#check @runKeeps_n12
#check @copyLS_keeps
#check @collapseLazyAtomLS_keeps
#check @kerfS_keeps
#print RunKeeps
#print GoalPre
#print RunPost
