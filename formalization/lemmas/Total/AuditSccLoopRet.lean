import lemmas.Total.SccLoopRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/SccLoopRet.lean` (track TOT, run fifteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @efGo_ret
#check @sccStep_ret
#check @sccLoop_ret

#print axioms efGo_ret
#print axioms sccLoop_ret
