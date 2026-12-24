module

public import core.Nock

/-! Definitions moved from `lemmas/Spec.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

@[expose] public section

namespace Formalization
namespace Nock

abbrev n2 (x y : Noun) : Noun :=
  C x y

abbrev n3 (x y z : Noun) : Noun :=
  C x (C y z)

abbrev n4 (w x y z : Noun) : Noun :=
  C w (C x (C y z))

abbrev slot (axis : Nat) : Noun :=
  n2 (A 0) (A axis)

abbrev quote (noun : Noun) : Noun :=
  n2 (A 1) noun

def wut : Noun -> Noun
  | Noun.atom _ => A 1
  | Noun.cell _ _ => A 0

def eqCode (left right : Noun) : Noun :=
  if left = right then A 0 else A 1

end Nock
end Formalization
