import lemmas.Total.RetKern

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

open Formalization.SkaModel.Total

#print axioms kernLoop_ret
#print axioms kernGate_ret
#print axioms kern_ret
#print axioms kerf_ret
#check @kernLoop_ret
#check @kern_ret
#check @kerf_ret
