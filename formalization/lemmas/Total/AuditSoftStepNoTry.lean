import lemmas.Total.SoftStepNoTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `SoftStepNoTry.lean` (track TOT, run twenty-three, task 2): the step of `SoftStepN` at an open call
with a recorded request and no try. -/

open Formalization.SkaModel.Total

#check @softStep_notry
#check @midView_lt
#check @reqOps_lt

#print axioms softStep_notry
