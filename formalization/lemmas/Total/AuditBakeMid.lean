import lemmas.Total.BakeMid

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `BakeMid.lean` (track TOT, run twenty-two, task 1): `BakeMid` is a theorem: the load of the baked
registers keeps `MidN`, at the baked need. -/

open Formalization.SkaModel.Total

#check @bakeNeed_perm
#check @gInv_bake
#check @gInv_self
#check @bakeMid

#print axioms bakeAll_count
#print axioms bakeGo_count
#print axioms bakeNeed_perm
#print axioms gInv_bake
#print axioms gInv_self
#print axioms addOps_live
#print axioms bakeMid
