module

public import core.Nock
public import lemmas.Run.Model.Fuel
public import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Hoon/Axis.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- `+peg`: the axis of `b` within the axis `a`. -/
def pegF (a b : Nat) : Nat :=
  if b = 1 then a else if b = 2 then a * 2 else if b = 3 then a * 2 + 1
  else if b < 1 then 0 else b % 2 + pegF a (b / 2) * 2
termination_by b
decreasing_by omega

end Hoon
end Formalization

end
