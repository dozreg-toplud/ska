import lemmas.Total.Scc

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/Scc.lean` (track TOT, run fifteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print Calls
#print SccIs
#check @rkOf_lt
#check @sccIs_cls
#check @sccIs_code
#check @inlinedM_retK
#check @inlinedM_retC
#check @askRank_scan

#print axioms rkOf_lt
#print axioms sccIs_cls
#print axioms sccIs_code
#print axioms askRank_scan
