import lemmas.Total.Instance

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/Instance.lean` (track TOT, run fifteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#print sccArm
#print unaryArm
#print armsOf
#print InvC
#print SoftRetAll
#check @sccArm_ret
#check @sccF_is
#check @unaryArm_ret
#check @fullAnswers_inst

#print axioms sccArm_ret
#print axioms sccF_is
#print axioms unaryArm_ret
#print axioms fullAnswers_inst

/-! The clause `nary` kept by the compile, and what a `%full` poke keeps. -/

#print UnaryFuel
#check @unaryRun_stable
#check @naryOK_write
#check @unaryArm_nary
#check @fullKeeps_inst

#print axioms unaryRun_stable
#print axioms naryOK_write
#print axioms unaryArm_nary
#print axioms fullKeeps_inst
