import lemmas.Total.ColBake

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColBake.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms bakeAll_some
#print axioms bakeGo_some
#print axioms bakeNeed_ret
#print axioms sureOfS_ret
#print axioms memberRes_ret
#check @bakeNeed_ret
#check @sureOfS_ret
#check @memberRes_ret
