import lemmas.Total.SoftFold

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
