import lemmas.Total.OptOnce

/-! Audit of the carried driver-level totality of `+optimize` (track TOT, run fifteen): `OptFuel`, `OptTopoT`,
`OptMono`, `OptInv`, `OptHopsT`, `OptLoop`, `OptOnce`: the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.TotOpt

#print StInv
#print PassTotal
#check @bbTopo_some
#check @removeHops_some
#check @removeEmptyMiddle_some
#check @structLoop_total
#check @optimizeOnce_total
#check @optLoop_total
#check @optimizeF_total
#check @optHalts_of

#print axioms bbTopo_some
#print axioms removeHops_some
#print axioms removeEmptyMiddle_some
#print axioms structLoop_total
#print axioms optimizeOnce_total
#print axioms optLoop_total
#print axioms optimizeF_total
#print axioms optHalts_of
