import core.Statement

/-!
# The challenge for `lake comparator`

The statement of the final theorem with no proof, for `lake comparator` to judge
the proof against (`comparator.json`): `Formalization.ska_full` of
`proofs/Top/Full.lean` must have this statement, with every definition the
statement names being the one of `core/`, must depend on no axiom outside the
permitted three, and must be accepted by the kernel.

This file imports `core/` alone.  It is a library of its own and no default
target, so a plain `lake build` does not build it.
-/

namespace Formalization

theorem ska_full : Ska.Full := sorry

end Formalization
