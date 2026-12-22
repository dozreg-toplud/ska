import lemmas.Total.RetTen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetTen.lean` (track TOT, run seven), and the statements owed. -/

open Formalization.SkaModel.Total

#print axioms ten_next
#print axioms runKeeps_n10
#check @ten_next
#check @runKeeps_n10
