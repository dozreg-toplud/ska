import lemmas.Total.NommGrow

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `NommGrow.lean` (track TOT, run twenty-one, task 3): the semantics of a nomm under a code table that
grows. -/

open Formalization.SkaModel.Total

#check @nommF_grow
#check @codeIn_real
#check @sureReadAt_scan

#print axioms nommStep_grow
#print axioms nommF_grow
#print axioms codeIn_real
#print axioms sureReadAt_scan
