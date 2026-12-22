import lemmas.Total.CodeClosed
import lemmas.Total.EnvCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `CodeClosed.lean` (track TOT, run twenty-three, task 3: (CODE-CLOSED) at the call graph, `%dire` at a
called bell) and of `EnvCong.lean` (task 4: the statement of the congruence, and `envCong` carried over from track FIN's `Drv.envCong`). -/

open Formalization.SkaModel.Total

#check @full_code
#check @dire_code
#check @creach_code
#check @callB_reach
#check @pokeKeepsGE
#check @direAnswersGE
#check @reachGE
#check @interpGE
#check @direGapC
#check @StrClosed
#check @direGapS
#check @CallAgree
#check @ShapeAgree
#check @EnvCong
#check @envCong

#print axioms direGapC
#print axioms direGapS
#print axioms reachGE
#print axioms interpGE
#print axioms CallAgree.mono
#print axioms envCong
