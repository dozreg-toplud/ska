import lemmas.Total.OptPassesTot

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `OptPassesTot.lean` (track TOT, run eighteen, task 1 a) and of the carried files of
`lemmas/Total/OptCarry/` that it stands on. -/

open Formalization.SkaModel.Total Formalization.SkaModel.TotOpt

#check @passTotalN_H
#check @firstKeep_H
#check @optIn_H
#check @optimizeH_ret
#check @readsLoop_of_reads
#check @optimizeH_ret_reads
#check @Formalization.SkaModel.TotOpt.Opt.driverTot_of
#check @Formalization.SkaModel.TotOpt.aliasRetN_of
#check @Formalization.SkaModel.TotOpt.switchRet_of
#check @Formalization.SkaModel.TotOpt.aliasReadsN
#check @Formalization.SkaModel.TotOpt.firstKeep_kept
#check @Formalization.SkaModel.TotOpt.readsLoop_of_fold
#check @Formalization.SkaModel.TotOpt.Opt.totInv_iff

#print axioms passTotalN_H
#print axioms firstKeep_H
#print axioms optIn_H
#print axioms optimizeH_ret
#print axioms readsLoop_of_reads
#print axioms optimizeH_ret_reads
#print axioms Formalization.SkaModel.TotOpt.Opt.driverTot_of
#print axioms Formalization.SkaModel.TotOpt.aliasRetN_of
#print axioms Formalization.SkaModel.TotOpt.switchRet_of
#print axioms Formalization.SkaModel.TotOpt.aliasReadsN
#print axioms Formalization.SkaModel.TotOpt.firstKeep_kept
#print axioms Formalization.SkaModel.TotOpt.readsLoop_of_fold
