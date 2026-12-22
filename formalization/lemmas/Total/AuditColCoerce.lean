import lemmas.Total.ColCoerce

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColCoerce.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms coerceLok_some
#print axioms sureNoneS_ret
#print axioms sureLoopS_ret
#print axioms coerceLazyS_ret
#print axioms walkEntsCoerce_ret
#print axioms coerceLazyLS_ret
#check @sureLoopS_ret
#check @coerceLazyS_ret
#check @coerceLazyLS_ret
