import lemmas.Total.DireGap

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `DireGap.lean` (track TOT, run twenty-two, task 4). -/

open Formalization.SkaModel.Total

#check @reachGapN
#check @direGapI

#print axioms reachGapN
#print axioms direGapI
