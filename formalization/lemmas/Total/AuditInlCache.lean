import lemmas.Total.InlCache

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/InlCache.lean` (track TOT, run seventeen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print InlInv
#check @inlWalk_mono
#check @inlinedM_mono
#check @withInl_const
#check @inlWalk_congr
#check @inlinedM_congr
#check @inlInv_empty
#check @tabX_eq
#check @get_foldl_inlPut
#check @inlInv_write
#check @inlInv_scan

#print axioms inlinedM_mono
#print axioms withInl_const
#print axioms inlinedM_congr
#print axioms inlInv_empty
#print axioms tabX_eq
#print axioms inlInv_write
#print axioms inlInv_scan
