import lemmas.Total.OptPasses

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/OptPasses.lean` (track TOT, run seventeen): the passes of the Hoon's `+optimize`. -/

open Formalization.SkaModel.Total

#print passesH
#print optimizeH
#print axioms passesH
#print axioms optimizeH
