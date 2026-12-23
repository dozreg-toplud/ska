import lemmas.Link.ModelEq.AliasEq
import lemmas.Link.ModelEq.KTree

/-!
# `join-info` and `join-imms` at the treaps of the pill link (track L2M, run three)

The twin of `+alias` (`lemmas/Link/ModelEq/AliasT.lean`) takes the two joins as parameters, and `aliasT_eq`
asks of them `JoinLaw` and `JoinImmsLaw` (`lemmas/Link/ModelEq/AliasRel.lean`).  Here they are DEFINED, at the
instance at which the arms of the compiler are linked, as the Hoon's loop (`KTr.join` of
`lemmas/Link/ModelEq/KTree.lean`, branch by branch as the Hoon has it):

* `joinInfoT jr` on `TreapMap mugF ν` (the map `info-local` is a map of the compiler model, a `HoonMap`: its
  value IS a tree, `KTr.ofTr`); the same-key branch gives `jr x y` (`join-reg`).
* `joinImmsT` on `FinMap κ (FinMap Nat Unit)` (the jug `imms-local` is on the class `Treap`, whose instance at
  the pill link is `FinMap`: its tree is read off the canonical noun, `KTr.treeOf`); the same-key branch gives
  the intersection, and drops the key when it is `~` (`immsV`).

WELL-FORMEDNESS.  The loop is right on maps that pass `+apt:by` (`KTr.Ok`).  Both types carry it: a
`TreapMap mugF ν` is a tree with `IsMap mugF` of its noun, and the noun of a `FinMap` is a map
(`FinMap.isMap_toNoun`).  So the two laws have NO hypothesis, and every map that the pass hands the joins has
the well-formedness by its type:

* `joinLaw_joinInfoT : JoinLaw (joinInfoT joinRegT)`
* `joinImmsLaw_joinImmsT : JoinImmsLaw joinImmsT`
* **`aliasT_eq_pill`**: `aliasT (joinInfoT joinRegT) joinImmsT nargs bl rev topo = aliasM (Ana.pickR FinMap)
  nargs bl rev topo`, no hypothesis.

`join-imms` keeps a key with the empty set inside an equal subtree and drops it elsewhere; `JoinImmsLaw` is by
members, so it holds on every jug, with or without an empty set.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock Hoon Compiler SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-! ## `join-info` -/

section info

attribute [local instance] SkaModel.Ana.tkeyNat

variable {ν : Type}

/-- **`join-info`** on two maps of the compiler model, for a `join-reg` `jr`: the Hoon's loop on the two trees. -/
noncomputable def joinInfoT (jr : ν → ν → ν) (a b : TreapMap mugF ν) : TreapMap mugF ν :=
  KTr.toMap (KTr.join KTr.uniK (fun x y => some (jr x y)) (KTr.ofTr a.1) (KTr.ofTr b.1))
    (KTr.join_uniK _ (KTr.ofTr_ok a) (KTr.ofTr_ok b)).ok

/-- The noun of `join-info` is the noun of the loop's tree. -/
theorem joinInfoT_toNoun (f : ν → Noun) (jr : ν → ν → ν) (a b : TreapMap mugF ν) :
    HoonMap.toNoun f (joinInfoT jr a b) =
      (KTr.join KTr.uniK (fun x y => some (jr x y)) (KTr.ofTr a.1) (KTr.ofTr b.1)).toNoun f :=
  KTr.toMap_toNoun f _ _

/-- **The lookups of `join-info`**: at a key of both maps `jr` of the two values, or the value itself when the
two are equal; no other key. -/
theorem joinInfoT_get (jr : ν → ν → ν) (a b : TreapMap mugF ν) (k : Nat) :
    (∀ x y, HoonMap.get a k = some x → HoonMap.get b k = some y →
      HoonMap.get (joinInfoT jr a b) k = some (jr x y) ∨ (x = y ∧ HoonMap.get (joinInfoT jr a b) k = some x)) ∧
    ((HoonMap.get a k = none ∨ HoonMap.get b k = none) → HoonMap.get (joinInfoT jr a b) k = none) := by
  have hs := KTr.join_uniK (fun x y => some (jr x y)) (KTr.ofTr_ok a) (KTr.ofTr_ok b)
  constructor
  · intro x y hx hy
    have hax := (KTr.ofTr_has a k x).2 hx
    have hby := (KTr.ofTr_has b k y).2 hy
    rcases hs.key k x y hax hby with ⟨v, hv⟩ | hn
    · obtain ⟨x', y', h1, h2, h3⟩ := hs.val k v hv
      have ex : x' = x := KTr.Has.unique (KTr.ofTr_ok a) hax h1
      have ey : y' = y := KTr.Has.unique (KTr.ofTr_ok b) hby h2
      rw [ex, ey] at h3
      have hg : HoonMap.get (joinInfoT jr a b) k = some v := (KTr.toMap_get _ _ k v).2 hv
      rcases h3 with h3 | ⟨e1, e2⟩
      · left
        have h3' : some (jr x y) = some v := h3
        rw [hg, ← h3']
      · right
        exact ⟨e1, by rw [hg, e2]⟩
    · have hn' : some (jr x y) = none := hn
      cases hn'
  · intro h
    cases hg : HoonMap.get (joinInfoT jr a b) k with
    | none => rfl
    | some v =>
      exfalso
      have hv := (KTr.toMap_get _ _ k v).1 hg
      obtain ⟨x', y', h1, h2, -⟩ := hs.val k v hv
      rcases h with h | h
      · rw [(KTr.ofTr_has a k x').1 h1] at h; cases h
      · rw [(KTr.ofTr_has b k y').1 h2] at h; cases h

end info

/-- **`JoinLaw` at the pill link**: `join-info` with the twin's `join-reg`. -/
theorem joinLaw_joinInfoT {M : Type → Type → Type} [Treap M] [TKey Nat] :
    JoinLaw (Map := TreapMap mugF) (M := M) (joinInfoT joinRegT) :=
  fun a b k => joinInfoT_get joinRegT a b k

/-! ## `join-imms` -/

section imms

variable {M : Type → Type → Type} [Treap M] [TKey Nat]

/-- The members of `+int:in`. -/
theorem get_intIn (a b : M Nat Unit) (k : Nat) :
    Treap.get (intIn a b) k = some () ↔ Treap.get a k = some () ∧ Treap.get b k = some () := by
  unfold intIn
  rw [get_intFold, Treap.get_empty, Treap.mem_tap]
  simp

/-- The value of `join-imms` at a key of both roots: `(~(int in q.n.a) q.n.b)`, and `none` (the key is
dropped) when it is `~`. -/
def immsV (x y : M Nat Unit) : Option (M Nat Unit) :=
  if (Treap.tap (intIn x y)).isEmpty then none else some (intIn x y)

variable {κ : Type} [DecidableEq κ] [TKey κ]

/-- **`join-imms`** on two jugs of the driver: the Hoon's loop on the two trees. -/
noncomputable def joinImmsT (a b : FinMap κ (FinMap Nat Unit)) : FinMap κ (FinMap Nat Unit) :=
  KTr.fin (KTr.join KTr.uniK immsV (KTr.treeOf a) (KTr.treeOf b))

/-- The noun of `join-imms` is the noun of the loop's tree. -/
theorem joinImmsT_toNoun (f : FinMap Nat Unit → Noun) (a b : FinMap κ (FinMap Nat Unit)) :
    (joinImmsT a b).toNoun f = (KTr.join KTr.uniK immsV (KTr.treeOf a) (KTr.treeOf b)).toNoun f :=
  KTr.fin_toNoun f (KTr.join_uniK immsV (KTr.treeOf_ok a) (KTr.treeOf_ok b)).ok

theorem memJu_fin (a : FinMap κ (FinMap Nat Unit)) (n : κ) (x : Nat) :
    memJu a n x ↔ ∃ s, a.1 n = some s ∧ Treap.get s x = some () := by
  unfold memJu getJu
  show Treap.get ((a.1 n).getD Treap.empty) x = some () ↔ _
  cases a.1 n with
  | none => simp [Treap.get_empty]
  | some s => simp

/-- **The members of `join-imms`**: those of both jugs. -/
theorem joinImmsT_mem (a b : FinMap κ (FinMap Nat Unit)) (n : κ) (x : Nat) :
    memJu (joinImmsT a b) n x ↔ memJu a n x ∧ memJu b n x := by
  have hs := KTr.join_uniK immsV (KTr.treeOf_ok a) (KTr.treeOf_ok b)
  rw [memJu_fin, memJu_fin, memJu_fin]
  constructor
  · rintro ⟨s, hs1, hx⟩
    have hh := (KTr.fin_get hs.ok n s).1 hs1
    obtain ⟨u, w, h1, h2, h3⟩ := hs.val n s hh
    have ha := (KTr.treeOf_has a n u).1 h1
    have hb := (KTr.treeOf_has b n w).1 h2
    rcases h3 with h3 | ⟨e1, e2⟩
    · unfold immsV at h3
      split at h3
      · cases h3
      · have e : intIn u w = s := Option.some.inj h3
        rw [← e, get_intIn] at hx
        exact ⟨⟨u, ha, hx.1⟩, ⟨w, hb, hx.2⟩⟩
    · rw [e2] at hx
      exact ⟨⟨u, ha, hx⟩, ⟨w, hb, e1 ▸ hx⟩⟩
  · rintro ⟨⟨u, ha, hxu⟩, ⟨w, hb, hxw⟩⟩
    have h1 := (KTr.treeOf_has a n u).2 ha
    have h2 := (KTr.treeOf_has b n w).2 hb
    have hi : Treap.get (intIn u w) x = some () := (get_intIn u w x).2 ⟨hxu, hxw⟩
    rcases hs.key n u w h1 h2 with ⟨v, hv⟩ | hn
    · obtain ⟨u', w', h1', h2', h3⟩ := hs.val n v hv
      have eu : u' = u := KTr.Has.unique (KTr.treeOf_ok a) h1 h1'
      have ew : w' = w := KTr.Has.unique (KTr.treeOf_ok b) h2 h2'
      rw [eu, ew] at h3
      refine ⟨v, (KTr.fin_get hs.ok n v).2 hv, ?_⟩
      rcases h3 with h3 | ⟨-, e2⟩
      · unfold immsV at h3
        split at h3
        · cases h3
        · rw [← Option.some.inj h3]
          exact hi
      · rw [e2]
        exact hxu
    · exfalso
      unfold immsV at hn
      split at hn
      · rename_i he
        have hm := (Treap.mem_tap (intIn u w) x ()).2 hi
        rw [List.isEmpty_iff] at he
        rw [he] at hm
        cases hm
      · cases hn

end imms

/-- **`JoinImmsLaw` at the pill link.** -/
theorem joinImmsLaw_joinImmsT [TKey Nat] : JoinImmsLaw (M := FinMap) joinImmsT :=
  fun a b n x => joinImmsT_mem a b n x

/-! ## The refinement of `+alias` with no hypothesis -/

section top

attribute [local instance] SkaModel.Ana.tkeyNat

/-- **The twin of `+alias` at the treaps of the pill link, with the Hoon's two joins, IS the model**: no
hypothesis on the instance, none on the input. -/
theorem aliasT_eq_pill [Opt.MapKeys (TreapMap mugF)] (nargs : Nat) (bl : TreapMap mugF Blob)
    (rev : TreapMap mugF (List Nat)) (topo : List Nat) :
    aliasT (M := FinMap) (joinInfoT joinRegT) joinImmsT nargs bl rev topo =
      aliasM (Ana.pickR FinMap) nargs bl rev topo := by
  have h := aliasT_eq (M := FinMap) joinLaw_joinInfoT joinImmsLaw_joinImmsT (fun s => finMap_tap_nodup s)
    nargs bl rev topo
  rw [pickT_eq_pickR] at h
  exact h

end top

end Link
end Formalization

#print axioms Formalization.Link.joinLaw_joinInfoT
#print axioms Formalization.Link.joinImmsLaw_joinImmsT
#print axioms Formalization.Link.aliasT_eq_pill
