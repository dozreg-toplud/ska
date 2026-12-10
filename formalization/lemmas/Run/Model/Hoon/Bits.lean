module

public import core.Nock
public import lemmas.Run.Model.Fuel
public import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Hoon/Bits.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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
