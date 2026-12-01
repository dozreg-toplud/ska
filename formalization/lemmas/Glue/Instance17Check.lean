import lemmas.Ska.CompRingCheck

/-!
# FINDING 2 of `Glue/Instance17.lean`, checked: a direct call compiles differently at two needs

`UnaryEnvIsR D hz` as stated until G4 (2026-12-01; `Glue/Assemble16.lean`, `UnaryOutD`, HISTORY)
held only if `finishLUCMR` gives the same code under every `need` at which it answers.  Here the whole-subject compile of the
direct call `[2 [0 1] [1 4 0 1] [~ b ~]]` (no memo key, the callee not pure) under the callee's
need `[%this ~]` and under `[%none ~]`: both answer, with different blocks (on the executable
instances `LS`, `FM` of `Ska/CompRingCheck.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The callee `[[& 0] 4 0 1]`. -/
def bell17 : Noun := C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))

/-- The direct call of `bell17` on the whole subject, no memo key. -/
def nomm17 : Nomm := Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN bell17, none))

/-- No ring, the code table has every bell, and the callee's need is `nd`. -/
def env17 (nd : NeedOrd) : CallEnv := { (envRing []).noRing with need := fun _ => some nd }

#guard (ringMono (env17 NeedOrd.this) nomm17 8).isSome
#guard (ringMono (env17 NeedOrd.none) nomm17 8).isSome
#guard ringMono (env17 NeedOrd.this) nomm17 8 != ringMono (env17 NeedOrd.none) nomm17 8

end Comp
end SkaModel
end Formalization
