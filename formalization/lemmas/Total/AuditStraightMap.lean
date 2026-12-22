import lemmas.Total.StraightMap

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `StraightMap.lean` (track TOT, run twenty-two, task 1): `StraightN` is a theorem: `+to-straight` of
any entry need (the map path with `+rer` numbering by first meeting included) gives `OptOK` from `MidN`. -/

open Formalization.SkaModel.Total

#check @toStraightF_specN
#check @straight_optOK_gen
#check @midN_inv
#check @straightN

#print axioms mapFold_tr
#print axioms trO_rer
#print axioms rewriteInputGo_spec
#print axioms toStraightF_specN
#print axioms straight_optOK_gen
#print axioms gLoc_unp
#print axioms midN_inv
#print axioms straightN
