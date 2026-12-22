import lemmas.Total.Demand

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/Demand.lean` (track TOT, run seventeen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print delKey
#print askedScc
#print compileAllD
#print wanted
#print pruneC
#print askedU
#print demandRun
#print EvC
#check @compileAllD_fst
#check @compileScc_mono
#check @compileUnary_mono
#check @EvC.subst
#check @EvC.of_mono
#check @evC_compileAllD
#check @evC_demandRun
#check @get_filter_key
#check @naryOK_prune
#check @demandRun_stable

#print axioms compileAllD_fst
#print axioms compileScc_mono
#print axioms compileUnary_mono
#print axioms EvC.subst
#print axioms EvC.of_mono
#print axioms EvC.filter
#print axioms evC_compileAllD
#print axioms evC_demandRun
#print axioms get_filter_key
#print axioms naryOK_prune
#print axioms demandRun_stable
