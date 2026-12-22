import lemmas.Total.UnaryDone

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axiom audit of `lemmas/Total/UnaryRet.lean` and `UnaryDone.lean` (track TOT, run eleven), and the statements. -/

open Formalization.SkaModel.Total

#print axioms kerfS_blk
#print axioms unary_noSoft
#print axioms termOK_gen0
#print axioms unaryStraight
#print axioms unaryText_ret
#print axioms unaryDone_eq
#print axioms unaryDone_ret

#check @kerfS_blk
#check @unary_noSoft
#check @UnaryStraight
#check @unaryStraight
#check @unaryText_ret
#check @unaryDone_ret
