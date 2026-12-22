import lemmas.Total.NaryWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `NaryWire.lean` (track TOT, run twenty-one, task 2): a predicate of the straights by arguments through
the driver. -/

open Formalization.SkaModel.Total

#check @MemberQ
#check @compileScc_q
#check @compileAll_q
#check @naryQ_unaryArm
#check @naryQ_sccArm

#print axioms compileScc_q
#print axioms compileAll_q
#print axioms unaryRunP_q
#print axioms sccRunP_q
#print axioms naryQ_unaryRunX
#print axioms naryQ_sccRunX
#print axioms naryQ_unaryArm
#print axioms naryQ_sccArm
