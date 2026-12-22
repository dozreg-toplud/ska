import lemmas.Total.PokeFuel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/OptN.lean` and `lemmas/Total/PokeFuel.lean` (track TOT, run fifteen): the statements and
their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.TotOpt Formalization.SkaModel.Total

#print ReadsKeep
#print PassTotalN
#print FirstKeep
#check @optimizeOnce_totalN
#check @optLoop_totalN
#check @optimizeF_totalN
#print compileStepF
#print pokeSF
#print optArm
#print OptIn
#print OptAnswers
#print OptInAll
#check @pokeSF_total
#check @optArm_ret
#check @fullAnswers_fuel
#check @fullAnswers_fuel_inst

#print axioms optimizeOnce_totalN
#print axioms optLoop_totalN
#print axioms optimizeF_totalN
#print axioms pokeSF_total
#print axioms optArm_ret
#print axioms fullAnswers_fuel
#print axioms fullAnswers_fuel_inst
