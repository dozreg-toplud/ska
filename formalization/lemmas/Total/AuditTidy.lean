import lemmas.Total.Tidy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/Tidy.lean` (track TOT, run four): the axioms of its top theorems. -/

open Formalization.SkaModel.Total

#print axioms RegsLe.nodup
#print axioms from_tidy
#print axioms spinSplit_tidy
#print axioms splitLS_tidy
#print axioms pastL_law
#print axioms NeedT.past
