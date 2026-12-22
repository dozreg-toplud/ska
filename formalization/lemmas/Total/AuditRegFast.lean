import lemmas.Total.RegFast

/-! Audit of `RegFast.lean` (track TOT, run eighteen, 2 a): the model of `+register-fast`, definitions only. -/

open Formalization.SkaModel.Total

#check @registerFastN
#check @registerTemplateN
#check @indexArms
#check @fastParent
#check @setUniN
#check @XN

#print axioms registerFastN
#print axioms registerFastNoun
#print axioms XN
