import lemmas.Total.PreOptN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `PreOptN.lean` (track TOT, run twenty-one, task 2): the statements for the walk at either mono and
the glue.  `WalkPreN`, `WalkPreB` and `FinishOpt` are DEFINITIONS (statements not proved); the theorems are the
readings between them. -/

open Formalization.SkaModel.Total

#check @PreOptN
#check @WalkPreN
#check @WalkPreB
#check @FinishOpt
#check @MemberOpt
#check @preOptN_iff
#check @walkPre_of_n
#check @walkPreB_iff
#check @memberOpt_of

#check @reqOps
#check @entOwn
#check @entSoft
#check @preViewN
#print axioms reqOps_empty
#print axioms preOptN_iff
#print axioms runModel_true_sofp
#print axioms walkPre_of_n
#print axioms walkPreB_iff
#print axioms memberDone_walk
#print axioms memberOpt_of
