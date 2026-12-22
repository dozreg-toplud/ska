import lemmas.Total.SweepEnds

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Audit of `lemmas/Total/SweepEnds.lean` (track TOT, run thirteen) -/

open Formalization.SkaModel.Total

#check @memberSweep_step
#check @meas
#check @lt6
#check @lt6_wf
#check @dirty_lt
#check @SwInv
#check @MemberRet
#check @sweepOne_step
#check @sweepFold_step
#check @sweepLoop_ends
#check @sweepLoop_ends0
#check @sweepLoop_mono
#check @sweepLoop_inv

#print axioms memberSweep_step
#print axioms lt6_wf
#print axioms dirty_lt
#print axioms sweepOne_step
#print axioms sweepFold_step
#print axioms sweepLoop_ends
#print axioms sweepLoop_ends0
#print axioms sweepLoop_mono
#print axioms sweepLoop_inv
