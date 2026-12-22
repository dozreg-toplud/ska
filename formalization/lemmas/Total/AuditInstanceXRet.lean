import lemmas.Total.InstanceXRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/InstanceXRet.lean` (track TOT, runs sixteen and seventeen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @unaryRunP_parts
#check @unaryRunX_stable
#check @unaryArmX_spec
#check @invX_empty
#check @fullAnswersX
#check @fullKeepsX

#print axioms unaryRunX_stable
#print axioms unaryArmX_spec
#print axioms invX_empty
#print axioms fullAnswersX
#print axioms fullKeepsX
