import lemmas.Total.RetRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of the theorems of `RetRun.lean` (track TOT, run three, 2026-12-17). -/

open Formalization.SkaModel.Total

#print axioms GoalOK.across
#print axioms SoftApart.post
#print axioms medeLS_sharp
#print axioms runKeeps_n1
#print axioms runKeeps_n0
#check @runKeeps_n0
#print RunKeeps
#print RunPost
#print axioms GoalOK.regsLt
#print axioms ApartT.post
#print axioms Hinted.some
#print axioms emit_retT
#print axioms ThOK.keepF
#print axioms ThOK.fresh
#print axioms simpleNextL_retT
#print axioms runLCX_n1_th
