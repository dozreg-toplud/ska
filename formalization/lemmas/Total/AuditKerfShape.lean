import lemmas.Total.KerfShape

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/KerfShape.lean` (track TOT, run twenty-one): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print GateSh
#print WSh
#check @kernGate_sh
#check @WSh.step
#check @walkEnts_sh
#check @kern_sh
#check @kerf_sh

#print axioms kerf_sh
