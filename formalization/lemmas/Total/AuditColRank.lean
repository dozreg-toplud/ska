import lemmas.Total.ColRank

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColRank.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms uni_rank
#print axioms dn_msgOrd
#print axioms rk_le
#check @uni_rank
#check @dn_msgOrd
