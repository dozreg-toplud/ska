import lemmas.Total.ColCover

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColCover.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms leO_msgNone
#print axioms leO_msgOrd
#print axioms leO_msgFix
#print axioms orig_cover
#print axioms leO_laxOut
#check @leO_msgOrd
#check @leO_msgFix
#check @orig_cover
#check @leO_laxOut
