module

public import core.Nock
public import proofs.Model.Fuel
public import proofs.Model.Hoon.MapModel
public import proofs.Model.Hoon.Treap
public import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Link/Hoon/Maps.lean`, which holds the declarations that go with them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- `+get:by`: the value under the key `b` in the treap, as a unit. -/
def getF (mug : Noun → Nat) (b : Noun) : Noun → Option Noun
  | Noun.atom 0 => some (A 0)
  | Noun.cell (Noun.cell p q) (Noun.cell l r) =>
    if b = p then some (C (A 0) q)
    else if gorF mug b p then getF mug b l else getF mug b r
  | _ => none

/-- On a map, `getF` finds the value of a key that the map holds. -/
theorem getF_some {mug : Noun → Nat} {a k v : Noun} (h : IsMap mug a) (hg : Get a k v) :
    getF mug k a = some (C (A 0) v) := by
  induction h with
  | nil => exact absurd hg Get_atom
  | @node p q l r hl hr hL hR ihl ihr =>
    rw [Get_node] at hg
    rcases hg with ⟨rfl, rfl⟩ | hg | hg
    · simp [getF]
    · have ⟨ne, g, _⟩ := hL _ _ hg
      simp [getF, ne, g, ihl hg]
    · have ⟨ne, g, _⟩ := hR _ _ hg
      have g' : ¬ gorF mug k p = true := fun g' => ne (gorF_antisymm mug g' g)
      simp [getF, ne, g', ihr hg]

/-- On a map, `getF` returns `~` for a key that the map does not hold. -/
theorem getF_none {mug : Noun → Nat} {a k : Noun} (h : IsMap mug a) (hg : ∀ v, ¬ Get a k v) :
    getF mug k a = some (A 0) := by
  induction h with
  | nil => rfl
  | @node p q l r hl hr hL hR ihl ihr =>
    have ne : k ≠ p := by
      rintro rfl
      exact hg q Get.here
    by_cases g : gorF mug k p = true
    · simp [getF, ne, g, ihl (fun v hv => hg v (Get.left hv))]
    · simp [getF, ne, g, ihr (fun v hv => hg v (Get.right hv))]

end Hoon
end Formalization

end
