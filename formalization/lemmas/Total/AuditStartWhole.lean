import lemmas.Total.StartWhole

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `StartWhole.lean` (track TOT, run twenty-one, task 3): FIN's `Whole` of the cache at the start of a
poke. -/

open Formalization.SkaModel.Total

#print WholeX
#print InvXW
#check @wanted_src
#check @demandScc_whole
#check @demandRun_whole
#check @whole_of
#check @startWhole
#check @startWhole_plan

#print axioms compileScc_all
#print axioms compileAllD_edges
#print axioms wanted_src
#print axioms wanted_root_edge
#print axioms demandScc_whole
#print axioms demandRun_whole
#print axioms wholeX_scan
#print axioms planX_order
#print axioms sccArmX_whole
#print axioms unaryArmX_whole
#print axioms whole_of
#print axioms stepKeepsW
#print axioms fullKeepsW
#print axioms fastKeepsW
#print axioms reachI_invW
#print axioms startWhole
#print axioms startWhole_plan
