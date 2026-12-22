import lemmas.Total.PreStraight

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/PreStraight.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print MidOpt
#check @mapBlocks_eq
#check @renameBlocks_get
#check @toStraightF_spec
#check @chase_chain
#check @chaseFin_shape
#check @straight_optOK

#print axioms mapBlocks_eq
#print axioms renameBlocks_get
#print axioms toStraightF_spec
#print axioms chase_chain
#print axioms chaseFin_shape
#print axioms straight_optOK
