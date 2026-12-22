import lemmas.Total.DrvStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Audit of `lemmas/Total/DrvStatic.lean` (track TOT, run thirteen) -/

open Formalization.SkaModel.Total

#check @callB
#check @needB
#check @MeanOK
#check @calledS_of
#check @TabOK
#check @Members
#check @OrderOK
#check @sndD_code
#check @sweepStatics
#check @sweepMember_ret
#check @memberRet_of
#check @maySweep_ret
#check @compileScc_sweeps
#check @compileScc_final

#print axioms calledS_of
#print axioms sndD_code
#print axioms sweepStatics
#print axioms sweepMember_ret
#print axioms memberRet_of
#print axioms maySweep_ret
#print axioms compileScc_sweeps
#print axioms compileScc_final
