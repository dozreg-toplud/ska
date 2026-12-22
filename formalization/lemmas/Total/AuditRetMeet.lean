import lemmas.Total.RetMeet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetMeet.lean` (track TOT, run seven), and the statements owed. -/

open Formalization.SkaModel.Total

#print axioms lookPath_ord
#print axioms sureRequireLook_ord
#print axioms lookOrd_some
#print axioms meetMoves_ret
#print axioms laxPre_ret
#print axioms meet_all
#print axioms meet_ret
#print axioms wholeInto_ret
#print axioms meetLax_ret
#check @lookPath_ord
#check @sureRequireLook_ord
#check @lookOrd_some
#check @meetMoves_ret
#check @meet_ret
#check @wholeInto_ret
#check @meetLax_ret
