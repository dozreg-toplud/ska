import lemmas.Total.ColDone

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColDone.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms StraightPre.keep
#print axioms finishS_none_ret
#print axioms msgOrdKept_some
#print axioms toStraightF_noLax
#print axioms memberDone_noLax
#print axioms memberFinish_ret
#print axioms memberDone_first_ret
#print axioms memberDone_ret
#check @TailHyp
#check @memberDone_noLax
#check @memberDone_first_ret
#check @memberDone_ret
