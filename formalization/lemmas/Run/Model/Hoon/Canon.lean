module

public import core.Nock
public import lemmas.Run.Model.Fuel
public import lemmas.Run.Model.Hoon.MapModel
public import lemmas.Run.Model.Hoon.Maps
public import lemmas.Run.Model.Hoon.RepBy
public import lemmas.Run.Model.Hoon.TapBy
public import lemmas.Run.Model.Hoon.Treap
public import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Hoon/Canon.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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
