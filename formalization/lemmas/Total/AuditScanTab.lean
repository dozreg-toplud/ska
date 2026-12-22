import lemmas.Total.ScanTab

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/ScanTab.lean` (track TOT, run fourteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print CallsCover
#check @mem_callB_siteBells
#check @annot_axis10
#check @scan_a10
#check @scan_closed
#check @scan_less
#check @callsCover_empty
#check @knowGo_cover
#check @finalFold_cover
#check @skaPokeB_cover
#check @scan_self

#print axioms mem_callB_siteBells
#print axioms annot_axis10
#print axioms scan_a10
#print axioms scan_closed
#print axioms scan_less
#print axioms callsCover_empty
#print axioms knowGo_cover
#print axioms know_cover
#print axioms finalFold_cover
#print axioms bakeGraph_cover
#print axioms skaPokeB_cover
#print axioms scan_self
