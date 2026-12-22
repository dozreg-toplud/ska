import lemmas.Total.FinPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/FinPes.lean` (track TOT, run nine, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms coerceSoftW_ret
#print axioms softConsM_ret
#print axioms monoTryLoop_pes
#print axioms straightPre_ext
#print axioms coerceSoftM_pes
#print axioms finPes_some_ret
#check @PesW
#check @coerceSoftM_pes
#check @finPes_some_ret
