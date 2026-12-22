import lemmas.Total.RetSplit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of the theorems of `RetSplit.lean` (track TOT, run three, 2026-12-17). -/

open Formalization.SkaModel.Total

#print axioms splitNeed_keeps
#print axioms splitLok_ret
#print axioms splitSure_keeps
#print axioms look0_half
#print axioms softLook_half
#print axioms softMake_sharp
#print axioms splitEntS_sharp
#print axioms spinSplitS_sharp
#print axioms goalOK_half
#print axioms splitLS_keeps
#print axioms splitNeed_regs
