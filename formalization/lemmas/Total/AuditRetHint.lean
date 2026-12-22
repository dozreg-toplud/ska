import lemmas.Total.RetHint

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetHint.lean` (track TOT, run five). -/

open Formalization.SkaModel.Total

#print axioms sndOK_sndOf
#print axioms pastIfL_keeps
#print axioms lazyBound_keeps
#print axioms run_copy
#print axioms ConsPost.seq
#print axioms RunPost.hint
#print axioms runKeeps_n11s
#print axioms runKeeps_n11d
#check @sndOK_sndOf
#check @pastIfL_keeps
#check @lazyBound_keeps
#check @run_copy
#check @runKeeps_n11s
#check @runKeeps_n11d
