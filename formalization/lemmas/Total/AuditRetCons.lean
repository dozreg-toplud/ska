import lemmas.Total.RetCons

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetCons.lean` (track TOT, run four). -/

open Formalization.SkaModel.Total

#print axioms past_softApart
#print axioms past_apart
#print axioms cons_core
#print axioms cons_next
#print axioms RunPost.of_keepL
#print axioms runKeeps_cons
#print axioms past_th
