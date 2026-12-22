import lemmas.Total.ColShape

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColShape.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms waysToI1_ok
#print axioms l2i_ok
#print axioms i12_ok
#print axioms laxOut_alloc
#print axioms hB_eq_wB
#print axioms shapeColT_ret
#print axioms allocRegsB_ret
#print axioms collapseShapeS_ret
#check @shapeColT_ret
#check @allocRegsB_ret
#check @collapseShapeS_ret
