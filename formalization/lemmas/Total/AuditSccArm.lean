import lemmas.Total.SccArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/SccArm.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print demandScc
#print readMembers
#print sccRunX
#print sccArmX
#print SccFuelC
#print sccCFuelX
#check @demandScc_stable
#check @demandScc_keys
#check @readMembers_get
#check @inlinedM_code
#check @tabX_inl_code
#check @writeBack_keys
#check @unaryArmX_keys
#check @sccArmX_keys
#check @compilePlanScan_stable
#check @sccRunP_parts
#check @sccRunX_stable
#check @sccArmX_spec

#print axioms demandScc_stable
#print axioms demandScc_keys
#print axioms readMembers_get
#print axioms tabX_inl_code
#print axioms writeBack_keys
#print axioms unaryArmX_keys
#print axioms sccArmX_keys
#print axioms compilePlanScan_stable
#print axioms sccRunP_parts
#print axioms sccRunX_stable
#print axioms sccArmX_spec
