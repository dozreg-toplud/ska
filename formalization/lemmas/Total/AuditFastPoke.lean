import lemmas.Total.FastPoke

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `FastPoke.lean` (track TOT, run nineteen): statements and axioms. -/

open Formalization.SkaModel.Total

#check @fastPokeN
#check @armsN
#check @fastRoll_keep
#check @fastKeepsXON
#check @fullAnswersN
#check @outerKeepsN
#check @reachN_inv
#check @haltsN
#print axioms fastRoll_keep
#print axioms fastKeepsXON
#print axioms fullAnswersN
#print axioms outerKeepsN
#print axioms haltsN
