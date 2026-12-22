import lemmas.Total.SoftFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `SoftFold.lean` (track TOT, run twenty-three, task 2): `+soft-done` as a fold of one step. -/

open Formalization.SkaModel.Total

#check @SoftPre
#check @SoftStepN
#check @softMid_of_step
#check @softDoneL_mid
#check @reqOps_del
#check @softStep_noreq

#print axioms softMid_of_step
#print axioms reqOps_del
#print axioms softStep_noreq
