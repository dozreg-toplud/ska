module

public import lemmas.Hoon.MapModel
public import lemmas.Run.Model.Hoon.Treap
/-!
What the models of `Hoon/MapModel.lean` do to a map.

`+dor` is a total order on nouns, hence `+gor` and `+mor` are total orders
for any `mug`.  `putF` on a map that satisfies `IsMap` returns a map that
satisfies `IsMap`, and its pairs are the old ones with the key `k` rebound
to `v`.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-! ## `+dor` is a total order -/

theorem dorF_refl (a : Noun) : dorF a a = true := by
  induction a with
  | atom n => simp [dorF]
  | cell h t _ iht => simp [dorF, iht]




/-! ## An order by a numeric key, with `+dor` on ties -/


theorem gorF_eq_korF (mug : Noun → Nat) : gorF mug = korF mug := rfl

theorem morF_eq_korF (mug : Noun → Nat) :
    morF mug = korF (fun a => mug (A (mug a))) := rfl

theorem korF_refl (f : Noun → Nat) (a : Noun) : korF f a a = true := by
  unfold korF
  rw [if_pos rfl]
  exact dorF_refl a




/-! ## `+gor` and `+mor` are total orders -/

theorem gorF_refl (mug : Noun → Nat) (a : Noun) : gorF mug a a = true :=
  korF_refl mug a





theorem morF_refl (mug : Noun → Nat) (a : Noun) : morF mug a a = true :=
  korF_refl (fun a => mug (A (mug a))) a

theorem morF_antisymm (mug : Noun → Nat) {a b : Noun}
    (h1 : morF mug a b = true) (h2 : morF mug b a = true) : a = b :=
  korF_antisymm (fun a => mug (A (mug a))) h1 h2




/-! ## Inversions -/




/-- A key has one value in a map. -/
theorem Get.unique {mug : Noun → Nat} {a k v v' : Noun} (h : IsMap mug a)
    (h1 : Get a k v) (h2 : Get a k v') : v = v' := by
  induction h with
  | nil => exact absurd h1 Get_atom
  | @node p q l r hl hr hL hR ihl ihr =>
    rw [Get_node] at h1 h2
    rcases h1 with ⟨e1, e1'⟩ | h1 | h1
    · rcases h2 with ⟨_, e2'⟩ | h2 | h2
      · rw [e1', e2']
      · exact absurd e1 (hL _ _ h2).1
      · exact absurd e1 (hR _ _ h2).1
    · rcases h2 with ⟨e2, _⟩ | h2 | h2
      · exact absurd e2 (hL _ _ h1).1
      · exact ihl h1 h2
      · exact absurd (gorF_antisymm mug (hL _ _ h1).2.1 (hR _ _ h2).2.1) (hL _ _ h1).1
    · rcases h2 with ⟨e2, _⟩ | h2 | h2
      · exact absurd e2 (hR _ _ h1).1
      · exact absurd (gorF_antisymm mug (hL _ _ h2).2.1 (hR _ _ h1).2.1) (hL _ _ h2).1
      · exact ihr h1 h2


/-! ## `putF` on a map -/



end Hoon
end Formalization

end
