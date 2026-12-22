import lemmas.Total.ColPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColPes.lean` (track TOT, run nine, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms softDone_re
#print axioms bakeGo_regs
#print axioms finishS_pes_ret
#print axioms memberDone_pes_ret
#check @PesHyp
#check @finishS_pes_ret
#check @memberDone_pes_ret
