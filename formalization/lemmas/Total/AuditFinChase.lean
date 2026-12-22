import lemmas.Total.FinChase

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of the theorems of `FinChase.lean` (track TOT, run three, 2026-12-17). -/

open Formalization.SkaModel.Total

#print axioms ChaseOK.wf
#print axioms ChaseOK.reach
