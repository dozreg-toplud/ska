import lemmas.Total.SccOfSpec

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/SccOfSpec.lean` (track TOT, runs sixteen and seventeen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @callsN_get
#check @sccsN_get
#check @scoReach_dec
#check @nclass_iff
#check @sccArmF_miss
#check @sccArmF_keeps
#check @sccsOK_scan
#check @sccFuelX_ok
#check @sccArmF_hits
#check @sccT_unique
#check @sccX_sccT
#check @sccX_is

#print axioms callsN_get
#print axioms sccsN_get
#print axioms scoReach_dec
#print axioms nclass_iff
#print axioms sccArmF_miss
#print axioms sccArmF_keeps
#print axioms sccsOK_scan
#print axioms sccFuelX_ok
#print axioms sccArmF_hits
#print axioms sccT_unique
#print axioms sccX_sccT
#print axioms sccX_is
