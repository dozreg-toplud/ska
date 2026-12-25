module

public import core.Nock
public import proofs.Model.Fuel
public import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Link/Hoon/Bits.lean`, which holds the declarations that go with them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- The number of blocks of `2 ^ a` bits in `b`. -/
def metF (a b : Nat) : Nat :=
  if h : b = 0 then 0 else metF a (b / 2 ^ (2 ^ a)) + 1
termination_by b
decreasing_by
  have : 1 < 2 ^ (2 ^ a) := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos a))
  exact Nat.div_lt_self (by omega) this

end Hoon
end Formalization

end
