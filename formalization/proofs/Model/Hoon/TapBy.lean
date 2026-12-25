module

public import core.Nock
public import proofs.Model.Fuel
public import proofs.Model.Hoon.MapModel
public import proofs.Model.Hoon.Treap
public import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Link/Hoon/TapBy.lean`, which holds the declarations that go with them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- The nodes of a tree in reverse order. -/
def tapList : Noun → List Noun
  | Noun.cell n (Noun.cell l r) => tapList r ++ n :: tapList l
  | _ => []

theorem mem_tapList {mug : Noun → Nat} {a : Noun} (h : IsMap mug a) (x : Noun) :
    x ∈ tapList a ↔ ∃ k v, x = C k v ∧ Get a k v := by
  induction h with
  | nil => simp [tapList, Get_atom]
  | @node p q l r _ _ _ _ ihl ihr =>
    simp only [tapList, List.mem_append, List.mem_cons, ihl, ihr]
    constructor
    · rintro (⟨k, v, rfl, hg⟩ | rfl | ⟨k, v, rfl, hg⟩)
      · exact ⟨k, v, rfl, Get.right hg⟩
      · exact ⟨p, q, rfl, Get.here⟩
      · exact ⟨k, v, rfl, Get.left hg⟩
    · rintro ⟨k, v, rfl, hg⟩
      rw [Get_node] at hg
      rcases hg with ⟨rfl, rfl⟩ | hg | hg
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨k, v, rfl, hg⟩)
      · exact Or.inl ⟨k, v, rfl, hg⟩

end Hoon
end Formalization

end
