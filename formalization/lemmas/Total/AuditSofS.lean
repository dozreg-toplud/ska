import lemmas.Total.SofS

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/SofS.lean` (track TOT, run ten, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms sofOK_sofTestS
#print axioms runBody_ret_instS
#check @sofOK_sofTestS
#check @runBody_ret_inst
#check @memberDone_pes_ret
