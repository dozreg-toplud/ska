import lemmas.Total.RegFastWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `RegFastUni.lean`, `RegFastRet.lean`, `RegFastWire.lean` (track TOT, run nineteen, task 1). -/

open Formalization.SkaModel.Total

#check @setUniF_mono
#check @setUniF_uniR
#check @uniPF_of_sets
#check @setUniN_spec
#check @JugOK
#check @RGN
#check @juPut_spec
#check @indexArms_spec
#check @darn_child
#check @normCD_child
#check @registerTemplateN_keep
#check @registerTemplateN_ret
#check @rfPast_ret
#check @rfCands_ret
#check @registerFastN_keep
#check @registerFastN_ret
#check @fastOK_N
#check @regsOK_N
#check @rgN_empty
#check @fullAnswersXON
#check @fullKeepsXON
#check @invXON_empty

#print axioms setUniF_uniR
#print axioms setUniN_spec
#print axioms registerFastN_keep
#print axioms registerFastN_ret
#print axioms fastOK_N
#print axioms regsOK_N
#print axioms fullAnswersXON
#print axioms fullKeepsXON
#print axioms invXON_empty
