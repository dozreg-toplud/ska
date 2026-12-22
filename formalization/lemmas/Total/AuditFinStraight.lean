import lemmas.Total.FinStraight

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/FinStraight.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms chase_ret
#print axioms chase_jmps
#print axioms renameBlocks_ret
#print axioms mapBlocks_ret
#print axioms toStraightF_ret
#print axioms finPes_none_ret
#check @StraightPre
#check @toStraightF_ret
