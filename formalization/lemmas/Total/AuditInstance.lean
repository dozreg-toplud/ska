import lemmas.Total.Instance

/-! Audit of `lemmas/Total/Instance.lean` (track TOT, run fifteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print sccArm
#print unaryArm
#print armsOf
#print InvC
#print SoftRetAll
#check @sccArm_ret
#check @sccF_is
#check @unaryArm_ret
#check @fullAnswers_inst

#print axioms sccArm_ret
#print axioms sccF_is
#print axioms unaryArm_ret
#print axioms fullAnswers_inst
