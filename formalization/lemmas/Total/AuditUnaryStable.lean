import lemmas.Total.UnaryStable

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/UnaryStable.lean` (track TOT, run fifteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @compileUnaryAll_stable
#check @compileUnaryTop_stable
#check @compileUnaryScan_stable

#print axioms compileUnaryAll_stable
#print axioms compileUnaryTop_stable
#print axioms compileUnaryScan_stable
