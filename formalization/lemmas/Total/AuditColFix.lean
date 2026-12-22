import lemmas.Total.ColFix

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColFix.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms fixRound_ok
#print axioms fixLoop_fuel
#print axioms orig_some
#print axioms inter2Collapse_ret
#check @fixLoop_fuel
#check @inter2Collapse_ret
