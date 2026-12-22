import lemmas.Total.GAvail

/-! Audit of `GAvail.lean` (track TOT, run twenty-three, task 2): the clause `first` of the path clauses in a
local form. -/

open Formalization.SkaModel.Total

#check @AvOK
#check @first_of_av
#check @av_of_first
#check @avOf_def

#print axioms first_of_av
#print axioms av_of_first
#print axioms avOf_def
