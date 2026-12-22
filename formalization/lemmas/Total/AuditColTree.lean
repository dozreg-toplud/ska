import lemmas.Total.ColTree

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColTree.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms waysScan_cover
#print axioms waysToI1_cover
#print axioms lokLess_mem
#print axioms lookFold_in
#print axioms i12_cover
#print axioms shapeCol_cover
#check @waysToI1_cover
#check @shapeCol_cover
