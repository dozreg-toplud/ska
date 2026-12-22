import lemmas.Total.RetKerf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetKerf.lean` (track TOT, run four). -/

open Formalization.SkaModel.Total

#print axioms kernTail_ret
#print axioms kernGateS_ret
#print axioms walkEntsKern_sharp
#print axioms kernS_keeps
#print axioms kerfS_keeps
#print axioms runKeeps_n12
