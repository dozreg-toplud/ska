import lemmas.Total.DireKeys

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/DireKeys.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print KeysIn
#check @foldlM_rel
#check @sweepLoop_nary
#check @final_keys
#check @compileScc_keys
#check @compileAll_keys
#check @compileUnary_keys
#check @pruneC_keys
#check @pruneC_get_keep
#check @mem_wanted_roots
#check @compileAllD_keys
#check @demandRun_keys

#print axioms foldlM_rel
#print axioms sweepLoop_nary
#print axioms final_keys
#print axioms compileScc_keys
#print axioms compileAll_keys
#print axioms compileUnary_keys
#print axioms pruneC_keys
#print axioms pruneC_get_keep
#print axioms mem_wanted_roots
#print axioms compileAllD_keys
#print axioms demandRun_keys
