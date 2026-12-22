import lemmas.Total.KerfProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/KerfProof.lean` (track TOT, run twenty-one): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print KerfMid
#print PreOpt
#print WalkPre
#check @kerfMid
#check @optInvX_of_walkPre

#print axioms kerfMid
#print axioms optInvX_of_walkPre
