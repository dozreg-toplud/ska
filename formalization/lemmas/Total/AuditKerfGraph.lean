import lemmas.Total.KerfGraph

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/KerfGraph.lean` (track TOT, run twenty-one): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print swL
#print Pref
#check @readAt_pref
#check @Pref.site
#check @pref_inv

#print axioms pref_inv
