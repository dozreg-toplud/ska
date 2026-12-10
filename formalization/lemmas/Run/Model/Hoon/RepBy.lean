module

public import core.Nock
public import lemmas.Run.Model.Fuel
public import lemmas.Run.Model.Hoon.MapModel
public import lemmas.Run.Model.Hoon.TapBy
public import lemmas.Run.Model.Hoon.Treap
public import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Hoon/RepBy.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- The nodes of a tree in pre-order: the root, the left subtree, the right
subtree. -/
def preorder : Noun → List Noun
  | Noun.cell n (Noun.cell l r) => n :: (preorder l ++ preorder r)
  | _ => []

/-- The nodes of a tree in pre-order are those that `+tap` lists. -/
theorem mem_preorder_tapList : ∀ (a x : Noun), x ∈ preorder a ↔ x ∈ tapList a
  | Noun.atom _, x => by simp [preorder, tapList]
  | Noun.cell n (Noun.atom _), x => by simp [preorder, tapList]
  | Noun.cell n (Noun.cell l r), x => by
    have hl := mem_preorder_tapList l x
    have hr := mem_preorder_tapList r x
    simp only [preorder, tapList, List.mem_cons, List.mem_append, hl, hr]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rintro (h | h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

end Hoon
end Formalization

end
