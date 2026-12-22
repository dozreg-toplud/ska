import lemmas.Total.JetAsk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `JetAsk.lean` (track TOT, run nineteen, task 2 c). -/

open Formalization.SkaModel.Total

#check @bakeLoop_jet
#check @bakeGraph_jet
#check @bakeFuel_jet
#check @skaPokeB_jet
#check @scanArmX_jet
#check @jetR
#check @jetX_eq
#check @jetR_ret
#check @scanArmX_jetR
#check @pokeSF_jetR

#print axioms bakeGraph_jet
#print axioms bakeFuel_jet
#print axioms scanArmX_jet
#print axioms jetX_eq
#print axioms jetR_ret
#print axioms scanArmX_jetR
#print axioms pokeSF_jetR
