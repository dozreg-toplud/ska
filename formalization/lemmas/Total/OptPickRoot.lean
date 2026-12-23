import lemmas.Total.OptPick
import lemmas.Compiler.TreapSet
import lemmas.Ska.OptAliasPick

/-!
# The choice `pickH` is the root of the Hoon's set noun (track TOT, run thirty)

`pickH` (`lemmas/Total/OptPick.lean`) is the `+mor`-first member of a list of registers.  Here, on nouns:

* `isMap_root_mor`: the key of the root of an `IsMap mugF` noun is `+mor`-before every other key (the heap
  clause of `IsMap`);
* **`pickH_root`**: a set noun `[n l r]` with `IsSet mugF` whose members are the registers of `l` has
  `n = pickH l`: what `n.res` and `n.intersect` of `+alias` read.  This is the statement a link of the pass
  against the Nock applies (the set nouns of the pill are `IsSet mugF`);
* **`pickH_eq_pickR`**: `pickH = Ana.pickR FinMap`, the choice of the old hand link of `+alias`
  (`lemmas/Compiler/OptLinkAlBodyImm.lean`, `sawRel_root` of `lemmas/Ska/OptAliasPickRoot.lean`): the first key of
  `rap` of the `+silt` of the list on the instance `FinMap`, whose nouns are built by `putF mugF`.  `pickR FinMap`
  is noncomputable; `pickH` is what the rows execute.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.Hoon Formalization.Compiler Formalization.SkaModel

attribute [local instance] SkaModel.Ana.tkeyNat

/-- The key of the root of a map noun is `+mor`-before every other key. -/
theorem isMap_root_mor {p q L R k v : Noun} (h : IsMap mugF (C (C p q) (C L R)))
    (hg : Get (C (C p q) (C L R)) k v) (hne : k ≠ p) : morF mugF p k = true := by
  cases h with
  | node hl hr h1 h2 =>
    cases hg with
    | here => exact absurd rfl hne
    | left g => exact (h1 k v g).2.2
    | right g => exact (h2 k v g).2.2

/-- **The root of a set noun whose members are the registers of `l` is `pickH l`** (`n.res`, `n.intersect` of
`+alias`). -/
theorem pickH_root {k : Nat} {L R : Noun} {l : List Nat} (hS : IsSet mugF (C (A k) (C L R)))
    (hm : ∀ x, Has (C (A k) (C L R)) (A x) ↔ x ∈ l) : pickH l = k := by
  unfold IsSet at hS
  rw [toMap_node] at hS
  refine pickH_unique ((hm k).mp ?_) fun y hy hne => ?_
  · show Get (toMap (C (A k) (C L R))) (A k) (A 0)
    rw [toMap_node]; exact Get.here
  · have hg : Get (toMap (C (A k) (C L R))) (A y) (A 0) := (hm y).mpr hy
    rw [toMap_node] at hg
    exact isMap_root_mor hS hg fun e => hne (Noun.atom.inj e)

/-- **`pickH` is the choice of the old hand link**: the first key of `rap` of the `+silt` of the list on
`FinMap`. -/
theorem pickH_eq_pickR : pickH = Ana.pickR FinMap := by
  funext l
  let m : FinMap Nat Unit := Ana.Treap.silt l
  have hrap : Ana.pickR FinMap l = match FinMap.rap m with | (k, _) :: _ => k | [] => 0 := rfl
  have hrap2 : FinMap.rap m = (preorder (m.toNoun fun _ => A 0)).filterMap m.entry := rfl
  have hm := FinMap.isMap_toNoun (fun _ => A 0) m
  have hget : ∀ kn vn, Get (m.toNoun fun _ => A 0) kn vn ↔ ∃ x, x ∈ l ∧ kn = A x ∧ vn = A 0 := fun kn vn => by
    rw [FinMap.get_toNoun]
    constructor
    · rintro ⟨x, u, hx, rfl, rfl⟩
      cases u
      exact ⟨x, (Ana.get_silt (M := FinMap) l x).mp hx, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨x, (), (Ana.get_silt (M := FinMap) l x).mpr hx, rfl, rfl⟩
  generalize hN : (m.toNoun fun _ => A 0) = N at hm hrap2 hget
  cases hm with
  | nil =>
    cases l with
    | nil => rw [hrap, hrap2]; rfl
    | cons x l => cases (hget (A x) (A 0)).mpr ⟨x, List.mem_cons_self, rfl, rfl⟩
  | @node p q L R hl hr h1 h2 =>
    have hroot : Get (m.toNoun fun _ => A 0) p q := hN ▸ Get.here
    obtain ⟨k, v, hk, rfl, rfl⟩ := (FinMap.get_toNoun _ m p q).mp hroot
    have he : m.entry (C (Ana.TKey.enc k) (A 0)) = some (k, ()) := by
      simp [FinMap.entry, FinMap.decode?_enc, hk]
    have hpk : Ana.pickR FinMap l = k := by
      rw [hrap, hrap2]
      simp only [preorder, List.filterMap_cons, he]
    rw [hpk]
    refine pickH_unique ((Ana.get_silt (M := FinMap) l k).mp hk) fun y hy hne => ?_
    have hg : Get (C (C (Ana.TKey.enc k) (A 0)) (C L R)) (A y) (A 0) := (hget (A y) (A 0)).mpr ⟨y, hy, rfl, rfl⟩
    exact isMap_root_mor (IsMap.node hl hr h1 h2) hg fun e => hne (Noun.atom.inj e)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.pickH_root
#print axioms Formalization.SkaModel.Total.pickH_eq_pickR
