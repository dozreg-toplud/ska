import core.Statement
import proofs.Top.Candidate

/-! The compiler proof is instantiated at the worker layout. Its gate
derivations run on the core loaded from the pill in `core/Pill.lean`. -/
namespace Formalization

/-- **`Ska.Full`, with no hypothesis.** -/
theorem ska_full : Ska.Full :=
  Top.Worker.correct.ska

end Formalization

#print axioms Formalization.ska_full
