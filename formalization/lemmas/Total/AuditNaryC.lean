import lemmas.Total.NaryC

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `ExecCong.lean` and `NaryC.lean` (track TOT, run twenty-two, task 2 (a), (b)). -/

open Formalization.SkaModel.Total

#check @execBlob_agree
#check @execEntry_agree
#check @progO_agree
#check @CutOf
#check @CutOf.exec
#check @prog_cut_args
#check @prog_cut_subj
#check @NaryOKc
#check @MonoOKc
#check @NaryOK.toC
#check @NaryOKc.of_agree
#check @mixO_at
#check @Filler
#check @finAt_of_fill
#check @finAt_of_naryc

#print axioms execPole_agree
#print axioms execBlob_agree
#print axioms execEntry_agree
#print axioms progO_agree
#print axioms CutOf.exec
#print axioms prog_cut_args
#print axioms prog_cut_subj
#print axioms NaryOK.toC
#print axioms MonoOK.toC
#print axioms NaryOKc.of_agree
#print axioms mixO_at
#print axioms finAt_of_fill
#print axioms finAt_of_naryc
