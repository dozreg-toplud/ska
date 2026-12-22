import lemmas.Total.KerfOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/KerfOps.lean` (track TOT, run twenty-one): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print RdP
#print KSh
#check @RdP.get
#check @RdP.ren
#check @aliasReads_ren_perm
#check @dsts_index
#check @kernLoop_sh
#check @kernNeed_sh
#check @lookPath_sh
#check @lookFold_sh
#check @sureRequireLook_sh

#print axioms RdP.get
#print axioms RdP.ren
#print axioms dsts_index
#print axioms kernNeed_sh
#print axioms sureRequireLook_sh
