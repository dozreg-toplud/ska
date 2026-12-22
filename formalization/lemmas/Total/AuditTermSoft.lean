import lemmas.Total.TermSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Audit of `lemmas/Total/TermSoft.lean` (track TOT, run twelve) -/

open Formalization.SkaModel.Total

#check @Grow.inv
#check @Inv.put
#check @softFlag_inv
#check @softEmitMean_inv
#check @SoftEnt
#check @softEmit_inv
#check @softDoneL_inv
#check @softDone_termL
#check @softDone_term
#check @member_term
#check @softEnt_of_blk
#check @member_softBlk
#check @member_softEnt
#check @pesHyp_of
#check @memberDone_tail_ret
#check @SoftBlk
#check @Join
#check @tailStraight_of
#check @pesLab_of

#print axioms monoTryLoop_grow
#print axioms softTry_grow
#print axioms softFlagLoop_grow
#print axioms softWalkM_grow
#print axioms softWalksM_grow
#print axioms triesFold_grow
#print axioms Grow.inv
#print axioms Inv.put
#print axioms softFlag_inv
#print axioms softEmitMean_inv
#print axioms softEmit_inv
#print axioms softDoneL_inv
#print axioms softDone_termL
#print axioms softDone_term
#print axioms member_term
#print axioms softEnt_of_blk
#print axioms member_softBlk
#print axioms member_softEnt
#print axioms pesHyp_of
#print axioms memberDone_tail_ret
#print axioms tailStraight_of
#print axioms pesLab_of

-- run thirteen: the clause `entry` through `+soft-done`
#check @Tgt
#check @softDone_tgt
#check @tailStraight_of3
#print axioms softDone_tgt
#print axioms tailStraight_of3
