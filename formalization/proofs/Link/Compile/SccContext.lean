import proofs.Link.Library.All
import proofs.generated.Pill.Arms

/-!
# The core of the driver's arms

`compileSccContext`, the core in which `+inlined`, `+rets-scc`, `+compile-scc-in` and `+compile-scc` are arms
(`..ride`), and the two library layers in it.  A file of its own, on the pill only, so that a statement about one
of these arms at the pill does not wait for the files of another.
-/

namespace Formalization.Link

open Nock Formalization.Pill

/-- The core of the driver's arms: the battery `s6` on the core of the types (`s7` on `[0 ana]`). -/
def compileSccContext : Noun := C armtab.«s6».bat (C armtab.«s7».bat (C (A 0) ana))

theorem compileSccContext_layer2 : slot? 65535 compileSccContext = some layer2 := by kernel_rfl

theorem compileSccContext_layer1 : slot? 131071 compileSccContext = some layer1 := by kernel_rfl

end Formalization.Link
