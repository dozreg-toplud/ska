import lemmas.Total.PesNorm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/PesNorm.lean` (track TOT, run nine, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms toStraightF_need
#print axioms coerceSoftM_shape
#print axioms memberDone_snorm
#check @toStraightF_need
#check @coerceSoftM_shape
#check @memberDone_snorm
