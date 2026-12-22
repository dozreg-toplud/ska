import lemmas.Total.ColMember

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColMember.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms collapseShapeS_shape
#print axioms coerceLazy_member
#check @coerceLazy_member
