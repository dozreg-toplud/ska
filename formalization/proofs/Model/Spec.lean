module

public import core.Nock

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Nock/Spec.lean`, which holds the declarations that go with them. -/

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
