import lemmas.Total.RetCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetCopy.lean` (track TOT, run four). -/

open Formalization.SkaModel.Total

#print axioms copyNeed_keeps
#print axioms count_matched
#print axioms tagsOnce_of_nodup
#print axioms mergeEnt_keeps
#print axioms mergeEntsS_keeps
#print axioms goalOK_copy
#print axioms copyLazyLS_keeps
#print axioms copyLS_keeps
