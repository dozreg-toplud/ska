import lemmas.Total.DireSteps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `FinishWire.lean` and `DireSteps.lean` (track TOT, run twenty-two, task 1). -/

open Formalization.SkaModel.Total

#check @finishOpt_of_steps
#check @direAnswersS
#check @reachI_invNS

#print axioms memberDone_str
#print axioms finishS_parts
#print axioms finishOpt_of_steps
#print axioms reachI_invNS
#print axioms direAnswersS
