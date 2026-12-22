import lemmas.Total.GhostRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `GhostRun.lean` (track TOT, run twenty-three, task 4: FIN's `naryOK_of_run_start` without `hold` at an
entry the run made, the step of the ghost table over one run under `NeedSame`, and the STATEMENT `SccCong` asked of
track FIN, not proved). -/

open Formalization.SkaModel.Total

#check @naryOK_of_run_made
#check @naryOK_ghost_step
#check @NeedSame
#check @TabAgree
#check @CacheAgree
#check @sccBells
#check @SccCong

#print axioms naryOK_of_run_made
#print axioms naryOK_ghost_step
