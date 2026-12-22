import lemmas.Total.RetFork

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetFork.lean` (track TOT, run five). -/

open Formalization.SkaModel.Total

#print axioms Keeps.hopU
#print axioms forkNeedGo_ret
#print axioms forkSure_ret
#print axioms sectThread_ret
#print axioms sect_ret
#print axioms six_simple
#print axioms sixNext_of
#print axioms runKeeps_n6
#check @forkSure_ret
#check @sect_ret
#check @six_simple
#check @LerfOK
#check @sixNext_of
#check @runKeeps_n6
