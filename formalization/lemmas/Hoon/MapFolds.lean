module

public import lemmas.Hoon.Sets
public import lemmas.Hoon.RepBy
public import lemmas.Hoon.Arith
import all lemmas.Pill.Arm.By
import all lemmas.Pill.Arm.In

/-!
`+key:by`, `+run:by`, `+any:by` and `+wyt` of the pill's `hoon.hoon`.

```hoon
++  key                                               ::  set of keys
  =<  $
  ~/  %key
  =+  b=`(set _?>(?=(^ a) p.n.a))`~
  |.  ^+  b
  ?~  a   b
  $(a r.a, b $(a l.a, b (~(put in b) p.n.a)))
::
++  run                                               ::  apply gate to values
  ~/  %run
  |*  b=gate
  |-
  ?~  a  a
  [n=[p=p.n.a q=(b q.n.a)] l=$(a l.a) r=$(a r.a)]
::
++  any                                               ::  logical OR
  ~/  %any
  |*  b=$-(* ?)
  |-  ^-  ?
  ?~  a
    |
  ?|((b q.n.a) $(a l.a) $(a r.a))
::
++  wyt                                               ::  depth of map
  =<  $
  ~%  %wyt  +  ~
  |.  ^-  @
  ?~(a 0 +((add $(a l.a) $(a r.a))))
```

`+wyt` of `+in` is the same noun as `+wyt` of `+by`.  It reads `+add` from the
context of the layer that holds the doors.

All three go through the nodes in pre-order: the root, then the left
subtree, then the right subtree.  `+key:by` puts each key into its set in that
order, `+run:by` slams the gate on the root's value before it maps the
subtrees, and `+any:by` stops at the first value in that order on which the
gate says yes.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

abbrev InIn (mug : Noun → Nat) (c : Noun) : Prop :=
  slot? in.axis c = some in.arm ∧ GorIn mug c ∧ MorIn mug c

/-! ## `+key:by` -/

/-- `+key:by` with the set `b` so far, as the Nock computes it. -/
def keyF (mug : Noun → Nat) : Noun → Noun → Option Noun
  | Noun.atom 0, b => some b
  | Noun.cell (Noun.cell p _) (Noun.cell l r), b =>
    match putInF mug p b with
    | some b1 =>
      match keyF mug l b1 with
      | some b2 => keyF mug r b2
      | none => none
    | none => none
  | _, _ => none

theorem key_arm (d : Noun) :
    nock d by.key.arm = nock (C by.key.battery (C (A 0) d)) by.key.battery := by
  nock_open by.key.arm; simp only [nock_exec]

theorem key_loop {mug : Noun → Nat} (ctx : Noun) (hc : InIn mug ctx) (B : Noun) :
    ∀ (a b out : Noun), keyF mug a b = some out →
      nock (C by.key.battery (C b (C B (C a ctx)))) by.key.battery = some out := by
  intro a b
  obtain ⟨hin, hgo, hmo⟩ := hc
  have hput := put_in_gate (mug := mug) ctx ⟨hgo, hmo⟩
  fun_induction keyF mug a b
  all_goals intro out h
  all_goals first
    | (simp at h; done)
    | skip
  all_goals first
    | (cases h
       nock_open by.key.battery
       simp [nock_exec, *]
       done)
    | (nock_open by.key.battery
       simp [nock_exec, in_arm, put_in_arm, *])

theorem keyF_spec {mug : Noun → Nat} {a : Noun} (h : IsMap mug a) : ∀ b, IsSet mug b →
    ∃ out, keyF mug a b = some out ∧ IsSet mug out ∧
      ∀ k, Has out k ↔ Has b k ∨ ∃ v, Get a k v := by
  induction h with
  | nil => intro b hb; exact ⟨b, rfl, hb, fun k => by simp [Get_atom]⟩
  | @node p q l r hl hr hL hR ihl ihr =>
    intro b hb
    obtain ⟨b1, h1, hb1, hh1⟩ := putInF_spec mug b p hb
    obtain ⟨b2, h2, hb2, hh2⟩ := ihl b1 hb1
    obtain ⟨b3, h3, hb3, hh3⟩ := ihr b2 hb2
    refine ⟨b3, by simp [keyF, h1, h2, h3], hb3, fun k => ?_⟩
    rw [hh3, hh2, hh1]
    constructor
    · rintro (((rfl | h) | ⟨v, h⟩) | ⟨v, h⟩)
      · exact Or.inr ⟨q, Get.here⟩
      · exact Or.inl h
      · exact Or.inr ⟨v, Get.left h⟩
      · exact Or.inr ⟨v, Get.right h⟩
    · rintro (h | ⟨v, h⟩)
      · exact Or.inl (Or.inl (Or.inr h))
      · rw [Get_node] at h
        rcases h with ⟨rfl, _⟩ | h | h
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inr ⟨v, h⟩)
        · exact Or.inr ⟨v, h⟩

/-- `~(key by a)` on a map: a set whose keys are exactly the keys of `a`. -/
theorem key_by {mug : Noun → Nat} (ctx : Noun) (hc : InIn mug ctx) (a : Noun) (h : IsMap mug a) :
    ∃ out, Eval (C by.battery (C a ctx)) by.key.arm out ∧ IsSet mug out ∧
      ∀ k, Has out k ↔ ∃ v, Get a k v := by
  obtain ⟨out, hk, hs, hh⟩ := keyF_spec h (A 0) IsMap.nil
  refine ⟨out, eval_of_nock ?_, hs, fun k => ?_⟩
  · rw [key_arm, key_loop ctx hc by.battery a (A 0) out hk]
  · rw [hh]
    constructor
    · rintro (h | h)
      · unfold Has at h; simp at h; exact absurd h Get_atom
      · exact h
    · exact Or.inr

/-! ## `+run:by` -/

/-! ## `+any:by` -/

/-! ## `+wyt` -/

theorem wyt_arm (d : Noun) :
    nock d by.wyt.arm = nock (C by.wyt.battery d) by.wyt.battery := by
  nock_open by.wyt.arm; simp only [nock_exec]

theorem wyt_loop (ctx : Noun) (hc : Below AddIn ctx) (B : Noun) : ∀ (a : Noun), Tree a →
    nock (C by.wyt.battery (C B (C a ctx))) by.wyt.battery = some (A (preorder a).length) := by
  obtain ⟨bat, t, rfl, hadd, hdec⟩ := hc.elim
  intro a h
  induction h with
  | nil => nock_open by.wyt.battery; simp [nock_exec, preorder]
  | @node n l r _ _ ihl ihr =>
    nock_open by.wyt.battery
    simp [nock_exec, ihl, ihr, hadd, add_gate t hdec, preorder]

end Hoon
end Formalization

end
