import lemmas.Total.RetCollapse

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetCollapse.lean` (track TOT, run four). -/

open Formalization.SkaModel.Total

#print axioms RunPost.seq
#print axioms run_reg
#print axioms ConsPost.toRun
#print axioms crashNeedS_inr_ret
#print axioms collapseGateS_ret
#print axioms walkEntsCollapse_sharp
#print axioms collapseHead_ret
#print axioms collapseLazyAtomLS_keeps
#print axioms runKeeps_n7
#print axioms runKeeps_n3
#print axioms runKeeps_n4
#print axioms runKeeps_n5
