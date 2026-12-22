import lemmas.Total.OptOneAnswer

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `OptOneAnswer.lean` (track TOT, run eighteen, 1 c). -/

open Formalization.SkaModel.Total Formalization.SkaModel.TotOpt

#check @switchChains_le
#check @optimizeF_le
#check @optimizeH_mono
#check @optArmH_eq
#check @optArmH_ok

#print axioms switchChains_le
#print axioms optimizeF_le
#print axioms optimizeH_mono
#print axioms optArmH_eq
#print axioms optArmH_ok
