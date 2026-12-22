import lemmas.Total.OptWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `OptWire.lean` (track TOT, run eighteen, 1 c). -/

open Formalization.SkaModel.Total

#check @OptOK
#check @OptInvX
#check @InvXO
#check @optOK_of_reads
#check @optIn_of_ok
#check @optArmH_ret
#check @pokeSF_state
#check @invXO_empty
#check @rootMonoX
#check @optInAllX
#check @fullAnswersXO
#check @fullKeepsXO

#print axioms optOK_of_reads
#print axioms optIn_of_ok
#print axioms optArmH_ret
#print axioms pokeSF_state
#print axioms invXO_empty
#print axioms rootMonoX
#print axioms optInAllX
#print axioms fullAnswersXO
#print axioms fullKeepsXO
