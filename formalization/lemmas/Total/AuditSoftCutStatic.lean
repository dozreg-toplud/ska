import lemmas.Total.SoftCutStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `SoftCutStatic.lean` (track TOT, run twenty-three, task 2): the ops of `+soft-cut`, statically. -/

open Formalization.SkaModel.Total

#check @CutS
#check @CutsS
#check @softCut_static
#check @softCuts_static
#check @RdOK.get

#print axioms softCut_static
#print axioms softCuts_static
