import lemmas.Total.SoftStepCases

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `SoftStepCases.lean` (track TOT, run twenty-three, task 2): the step of `SoftMid` by cases. -/

open Formalization.SkaModel.Total

#check @SoftStepTries01
#check @SoftStepTries2
#check @softStepN_of_tries
#check @softMid_of_tries
#check @finishOpt_of_tries

#print axioms softStepN_of_tries
#print axioms softMid_of_tries
#print axioms finishOpt_of_tries
