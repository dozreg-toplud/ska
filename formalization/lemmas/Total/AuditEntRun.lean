import lemmas.Total.EntRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Audit of `lemmas/Total/EntRun.lean` (track TOT, run thirteen) -/

open Formalization.SkaModel.Total

#print EntG
#print EntN
#print RunKeepsE
#check @FinS.softFrom
#check @FinS.medeGateS
#check @medeLS_tgt
#check @runKeepsE_n0
#check @runKeepsE_n1
#check @runKeepsE_of
#check @entryRun
#check @tailStraight_ofS
#check @tailHyp_soft

#print axioms FinS.softFrom
#print axioms FinS.medeGateS
#print axioms medeLS_tgt
#print axioms runKeepsE_n0
#print axioms runKeepsE_n1
#print axioms runKeepsE_of
#print axioms entryRun
#print axioms tailStraight_ofS
#print axioms tailHyp_soft
