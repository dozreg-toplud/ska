import lemmas.Total.Inlined

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/Inlined.lean` (track TOT, run fourteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print nommSize
#print inlCand
#print inlTry
#print inlinedM
#print InlOK
#print withInl
#print sccOrd
#check @inlWalk_ret
#check @inlCand_rank
#check @inlinedM_ret
#check @members_inl
#check @sccOK_inl
#check @compileUnaryTop_ret

#print axioms inlWalk_ret
#print axioms inlCand_rank
#print axioms inlinedM_ret
#print axioms members_inl
#print axioms sccOrd_mem
#print axioms sccOK_inl
#print axioms compileUnaryTop_ret
