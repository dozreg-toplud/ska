import lemmas.Total.PesShape

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/PesShape.lean` (track TOT, run nine, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms pesW_norm
#print axioms msgNone_pesW
#print axioms msgOne_this_pesW
#print axioms msgOrdKept_pesW
#print axioms bakeNeed_norm
#check @SNormO
#check @SNormN
#check @msgOrdKept_pesW
#check @bakeNeed_norm
