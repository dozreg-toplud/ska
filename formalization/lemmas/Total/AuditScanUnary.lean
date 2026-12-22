import lemmas.Total.ScanUnary

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/ScanUnary.lean` (track TOT, run fourteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print scanTab
#check @compileUnaryScan_ret

#print axioms compileUnaryScan_ret
