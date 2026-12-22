import lemmas.Total.ScanFlags

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/ScanFlags.lean` (track TOT, run fifteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print sccAll
#print flagsAll
#print flagOf
#check @flagsAll_ret
#check @scan_flag

#print axioms flagsAll_ret
#print axioms scan_flag
