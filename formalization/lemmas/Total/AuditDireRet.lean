import lemmas.Total.DireRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `DireRet.lean` (track TOT, run twenty-one, task 2): a `%dire` poke returns.  `WalkPre`, `WalkPreN`
and `FinishOpt` are premises (definitions, not proved). -/

open Formalization.SkaModel.Total

#print InvXN
#check @stepKeepsN
#check @stepAnswersN
#check @direAnswersN
#check @pokeKeepsNI
#check @reachI_invN
#check @direAnswersI

#print axioms invXN_empty
#print axioms stepKeepsN
#print axioms stepAnswersN
#print axioms direKeepsN
#print axioms direAnswersN
#print axioms fullKeepsN
#print axioms fastKeepsN
#print axioms pokeKeepsNI
#print axioms reachI_invN
#print axioms direAnswersI
