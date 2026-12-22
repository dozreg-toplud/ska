import lemmas.Total.FastPoke
import lemmas.Total.TreapC

/-! Audit (track TOT, run nineteen): the theorems of the poke at the computable instance `CMap` of `Treap`, the
instance over which the rows run. -/

open Formalization.SkaModel.Total

#check (@fullAnswersN CMap treapCMap)
#check (@outerKeepsN CMap treapCMap)
#check (@haltsN CMap treapCMap)
#check (@fastKeepsXON CMap treapCMap)
