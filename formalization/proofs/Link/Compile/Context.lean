import proofs.generated.Link.CompileScc.SecondFact

namespace Formalization.Link
open Nock Pill Gen.CompileScc

/-- The core of the driver's arms: the battery `s6` on the core of the types (`s7` on `[0 ana]`). -/
def compileSccContext : Noun := C armtab.«s6».bat (C armtab.«s7».bat (C (A 0) ana))

/-- The pill's core fits what the bell of `+scc-of` knows of its context (`prove_fits`: every literal one kernel
evaluation). -/
theorem compileSccContext_dso_fits : fits store scc_of_hit_context compileSccContext := by unfold compileSccContext; prove_fits

end Formalization.Link
