import lemmas.Total.DirePoke

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/DirePoke.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel Formalization.SkaModel.Total

#print StepArms
#print InvXD
#print armsI
#check @invXD_empty
#check @scanKeepsD
#check @stepKeepsD
#check @direKeepsD
#check @fullKeepsD
#check @fastPokeN_cache
#check @fastKeepsD
#check @stepArms_I
#check @pokeKeepsI
#check @fastKeepsI
#check @fullAnswersI
#check @reachI_invD
#check @haltsI

#print axioms invXD_empty
#print axioms scanKeepsD
#print axioms stepKeepsD
#print axioms direKeepsD
#print axioms fullKeepsD
#print axioms fastKeepsD
#print axioms pokeKeepsI
#print axioms fastKeepsI
#print axioms fullAnswersI
#print axioms reachI_invD
#print axioms haltsI
