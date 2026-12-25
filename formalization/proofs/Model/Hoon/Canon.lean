module

public import core.Nock
public import proofs.Model.Fuel
public import proofs.Model.Hoon.MapModel
public import proofs.Model.Hoon.Maps
public import proofs.Model.Hoon.RepBy
public import proofs.Model.Hoon.TapBy
public import proofs.Model.Hoon.Treap
public import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Link/Hoon/Canon.lean`, which holds the declarations that go with them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- The members of the pre-order of a map are its pairs. -/
theorem mem_preorder {mug : Noun → Nat} {a : Noun} (h : IsMap mug a) (x : Noun) :
    x ∈ preorder a ↔ ∃ k v, x = C k v ∧ Get a k v :=
  (mem_preorder_tapList a x).trans (mem_tapList h x)

end Hoon
end Formalization

end
