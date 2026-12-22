import lemmas.Total.RetInto

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetInto.lean` (track TOT, run seven), and the statements owed. -/

open Formalization.SkaModel.Total

#print axioms intoLoop_retRR
#print axioms intoLoop_law
#print axioms intoSure_keeps
#print axioms softLook_under
#print axioms softIntoLoop_tidy
#print axioms softIntoLoop_sharp
#print axioms intoEntS_sharp
#print axioms intoLS_keeps
#check @intoSure_keeps
#check @softIntoLoop_sharp
#check @intoEntS_sharp
#check @intoLS_keeps
