import lemmas.Total.LaxOrd

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/LaxOrd.lean` (track TOT, run six). -/

open Formalization.SkaModel.Total

#print axioms leO_trans
#print axioms leO_uni
#print axioms leO_uni_left
#print axioms normO_lookOrd
#print axioms laxOrd_ne_none
#print axioms laxOrd_whole
#print axioms meetO_of_whole
#print axioms laxOrd_meetO
#print axioms laxOrd_alloc
