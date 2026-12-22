import lemmas.Total.RetBody

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetBody.lean` (track TOT, run five). -/

open Formalization.SkaModel.Total

#print axioms fresh_gen0
#print axioms runBody_ret
#print axioms runBody_ret_inst
#check @runBody_ret
#check @runBody_ret_inst
