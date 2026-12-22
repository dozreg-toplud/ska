import lemmas.Total.GSwap

/-! Audit of `GSwap.lean` (track TOT, run twenty-three, task 2): the path clauses when the ops at the end of one
block are exchanged. -/

open Formalization.SkaModel.Total

#check @gInv_swap
#check @nodup_fm_idx

#print axioms gInv_swap
