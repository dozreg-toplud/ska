import lemmas.Total.GapFields

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/GapFields.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print StBridge
#print pkOf
#print InvOf
#check @pkOf_keeps
#check @halting_of
#check @invKept_of
#check @invStart_of
#check @pokeKeeps_of
#check @haltingI
#check @invKeptI
#check @invStartI
#check @pokeKeepsGapI
#check @reachGapI
#check @haltsGapI

#print axioms pkOf_keeps
#print axioms halting_of
#print axioms invKept_of
#print axioms invStart_of
#print axioms pokeKeeps_of
#print axioms haltingI
#print axioms invKeptI
#print axioms invStartI
#print axioms pokeKeepsGapI
#print axioms reachGapI
#print axioms haltsGapI
