import lemmas.Total.PreWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/PreWire.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print KerfMid
#print UnaryOpt
#check @unaryOpt_of
#check @compileUnary_opt
#check @unaryRunP_opt
#check @optInvX_of
#check @optInvX_of_walk

#print axioms unaryOpt_of
#print axioms compileUnary_opt
#print axioms unaryRunP_opt
#print axioms optInvX_of
#print axioms optInvX_of_walk
