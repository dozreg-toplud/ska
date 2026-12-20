import lemmas.Total.ColCoerce

/-! # (COVER) from three clauses on shapes (track TOT, run eight, 2026-12-20)

`Cover less ned sur` (`ColCoerce.lean`) is about the target of `+coerce-sure`: the need of an entry with the looks
that neither the cape nor the collapsed shape answers, made sure by `+look-ord`.  This file reduces it to three
clauses on the shape `P` of the registers and the shape `n` of the need (`cover_of`):

* `LeO n P`: the need is under the shape;
* `InO P a` for every look `a` that the cape does not know: the shape answers the look, with cells down to the
  axis or with a whole noun on the way;
* `¬ LaxOn P n a` for every such look: the look does not go through a `%lax` of the need at a place down to which
  the shape is cells.  (`+look-ord` makes a `%lax` that a look goes into a `%both`: the noun is fetched whole.  A
  shape that is a cell there has no whole register for it, and `sure-loop` crashes at `?>  ?=(^ up)`.)

The lemmas on `+look-ord` (`sureLook`): its product is above its argument (`leO_sureLook_self`), answers the look
(`inO_sureLook`), is never `%none`, makes no new `%lax` on the way of another look (`laxOn_sureLook`), and is under
a shape that answers the look whole (`leO_sureLook`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## 1. Three readings of an axis in a shape -/

/-- The axis is in the shape as `+axe-in-need` reads it: cells or `%both`s all the way down. -/
def axIn : NeedOrd → Nat → Bool
  | NeedOrd.pair p q, a => decide (a ≤ 1) || (if cap a = 2 then axIn p (mas a) else axIn q (mas a))
  | NeedOrd.both p q, a => decide (a ≤ 1) || (if cap a = 2 then axIn p (mas a) else axIn q (mas a))
  | _, a => decide (a ≤ 1)

/-- The shape answers a look at the axis: cells down to it, or a whole noun on the way. -/
def InO : NeedOrd → Nat → Prop
  | NeedOrd.pair p q, a => a ≤ 1 ∨ (if cap a = 2 then InO p (mas a) else InO q (mas a))
  | NeedOrd.this, _ => True
  | NeedOrd.both _ _, _ => True
  | _, a => a ≤ 1

/-- The look at the axis goes through a `%lax` of the need (second argument) at a place down to which the shape
(first argument) is cells. -/
def LaxOn : NeedOrd → NeedOrd → Nat → Prop
  | NeedOrd.pair _ _, NeedOrd.lax _ _, a => 1 < a
  | NeedOrd.pair pp pq, NeedOrd.pair p q, a =>
    1 < a ∧ (if cap a = 2 then LaxOn pp p (mas a) else LaxOn pq q (mas a))
  | _, _, _ => False

theorem inO_le_one (s : NeedOrd) {a : Nat} (h : a ≤ 1) : InO s a := by
  cases s <;> simp [InO, h]

theorem laxOn_none (P : NeedOrd) (a : Nat) : ¬ LaxOn P NeedOrd.none a := by
  cases P <;> simp [LaxOn]

theorem laxOn_this (P : NeedOrd) (a : Nat) : ¬ LaxOn P NeedOrd.this a := by
  cases P <;> simp [LaxOn]

theorem laxOn_both (P h t : NeedOrd) (a : Nat) : ¬ LaxOn P (NeedOrd.both h t) a := by
  cases P <;> simp [LaxOn]

/-- A look that a shape answers is answered by every shape above it. -/
theorem inO_mono : ∀ (s s' : NeedOrd) (a : Nat), InO s a → LeO s s' → InO s' a
  | NeedOrd.none, s', a, h, _ => inO_le_one s' h
  | NeedOrd.lax _ _, s', a, h, _ => inO_le_one s' h
  | NeedOrd.this, s', a, _, hl => by cases s' <;> simp [LeO, InO] at hl ⊢
  | NeedOrd.both _ _, s', a, _, hl => by cases s' <;> simp [LeO, InO] at hl ⊢
  | NeedOrd.pair p q, s', a, h, hl => by
    cases s' with
    | none => simp [LeO] at hl
    | lax _ _ => simp [LeO] at hl
    | this => trivial
    | both _ _ => trivial
    | pair p' q' =>
      simp only [LeO] at hl
      simp only [InO] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        split
        · rename_i c; rw [if_pos c] at h; exact inO_mono p p' _ h hl.1
        · rename_i c; rw [if_neg c] at h; exact inO_mono q q' _ h hl.2

/-- `+axe-in-need` on a need with no `%lax`, on its shape. -/
theorem axeInNeedL_ord : ∀ (ned : Need) (a : Nat), noLax ned = true →
    axeInNeedL a ned = some (axIn (needToOrd ned) a)
  | Need.none, a, _ => by rw [axeInNeedL]; split <;> simp_all [axIn, needToOrd]
  | Need.this _, a, _ => by rw [axeInNeedL]; split <;> simp_all [axIn, needToOrd]
  | Need.lax _ _ _ _, a, h => by simp [noLax] at h
  | Need.pair p q, a, h => by
    simp only [noLax, Bool.and_eq_true] at h
    rw [axeInNeedL]
    split
    · rename_i c; simp [axIn, needToOrd, c]
    · rename_i c
      simp only [axIn, needToOrd, c, decide_false, Bool.false_or]
      split
      · exact axeInNeedL_ord p _ h.1
      · exact axeInNeedL_ord q _ h.2
  | Need.both _ p q, a, h => by
    simp only [noLax, Bool.and_eq_true] at h
    rw [axeInNeedL]
    split
    · rename_i c; simp [axIn, needToOrd, c]
    · rename_i c
      simp only [axIn, needToOrd, c, decide_false, Bool.false_or]
      split
      · exact axeInNeedL_ord p _ h.1
      · exact axeInNeedL_ord q _ h.2

/-! ## 2. `+look-ord` at one axis -/

theorem sureLook_low {a : Nat} (h : a ≤ 1) (n : NeedOrd) :
    sureLook a n = if n = NeedOrd.none then NeedOrd.this else n := by
  rw [sureLook, dif_pos h]

theorem sureLook_deep {a : Nat} (h : ¬ a ≤ 1) (n : NeedOrd) :
    sureLook a n = ordRebuild n (if cap a = 2 then consOrd (sureLook (mas a) (ordHalves n).1) (ordHalves n).2
      else consOrd (ordHalves n).1 (sureLook (mas a) (ordHalves n).2)) := by
  rw [sureLook, dif_neg h]

/-- The rebuild under a `%this`, a `%both` or a `%lax` is whole. -/
theorem rebuild_whole {n : NeedOrd} (hn : n ≠ NeedOrd.none) (hp : ∀ p q, n ≠ NeedOrd.pair p q) (x : NeedOrd) :
    ordRebuild n x = NeedOrd.this ∨ ∃ a b, ordRebuild n x = NeedOrd.both a b := by
  cases n with
  | none => exact absurd rfl hn
  | pair p q => exact absurd rfl (hp p q)
  | this => cases x <;> simp [ordRebuild]
  | both _ _ => cases x <;> simp [ordRebuild]
  | lax _ _ => cases x <;> simp [ordRebuild]

theorem cons_ne_left {u v : NeedOrd} (h : u ≠ NeedOrd.none) : consOrd u v = NeedOrd.pair u v := by
  unfold consOrd; rw [if_neg (fun c => h c.1)]

theorem cons_ne_right {u v : NeedOrd} (h : v ≠ NeedOrd.none) : consOrd u v = NeedOrd.pair u v := by
  unfold consOrd; rw [if_neg (fun c => h c.2)]

/-- `+look-ord` never gives `%none`. -/
theorem sureLook_ne_none : ∀ (a : Nat) (n : NeedOrd), sureLook a n ≠ NeedOrd.none := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro n
    by_cases h : a ≤ 1
    · rw [sureLook_low h]; split
      · simp
      · assumption
    · rw [sureLook_deep h]
      have hm := mas_lt a (by omega)
      by_cases hw : n = NeedOrd.none ∨ ∃ p q, n = NeedOrd.pair p q
      · have hr : ∀ x, ordRebuild n x = x := by
          intro x
          rcases hw with rfl | ⟨p, q, rfl⟩ <;> rfl
        rw [hr]
        split
        · rw [cons_ne_left (ih _ hm _)]; simp
        · rw [cons_ne_right (ih _ hm _)]; simp
      · rcases rebuild_whole (fun c => hw (Or.inl c)) (fun p q c => hw (Or.inr ⟨p, q, c⟩)) _ with e | ⟨x, y, e⟩
        · rw [e]; simp
        · rw [e]; simp

theorem leO_whole {t s : NeedOrd} (h : s = NeedOrd.this ∨ ∃ a b, s = NeedOrd.both a b) : LeO t s := by
  rcases h with rfl | ⟨a, b, rfl⟩
  · exact leO_this _
  · exact leO_both _ _ _

/-- **`+look-ord` at an axis is above its argument.** -/
theorem leO_sureLook_self : ∀ (a : Nat) (n : NeedOrd), NormO n → LeO n (sureLook a n) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro n hn
    by_cases h : a ≤ 1
    · rw [sureLook_low h]; split
      · rename_i c; rw [c]; exact leO_none _
      · exact leO_refl _
    · rw [sureLook_deep h]
      have hm := mas_lt a (by omega)
      cases n with
      | none => exact leO_none _
      | this => exact leO_whole (rebuild_whole (by simp) (by simp) _)
      | both _ _ => exact leO_whole (rebuild_whole (by simp) (by simp) _)
      | lax _ _ => exact leO_whole (rebuild_whole (by simp) (by simp) _)
      | pair p q =>
        show LeO (NeedOrd.pair p q) (if cap a = 2 then consOrd (sureLook (mas a) p) q
          else consOrd p (sureLook (mas a) q))
        split
        · exact leO_pair_cons hn.1 (ih _ hm p hn.2.1) (leO_refl q)
        · exact leO_pair_cons hn.1 (leO_refl p) (ih _ hm q hn.2.2)

/-- **`+look-ord` at an axis answers the look.** -/
theorem inO_sureLook : ∀ (a : Nat) (n : NeedOrd), InO (sureLook a n) a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro n
    by_cases h : a ≤ 1
    · exact inO_le_one _ h
    · rw [sureLook_deep h]
      have hm := mas_lt a (by omega)
      by_cases hw : n = NeedOrd.none ∨ ∃ p q, n = NeedOrd.pair p q
      · have hr : ∀ x, ordRebuild n x = x := by
          intro x
          rcases hw with rfl | ⟨p, q, rfl⟩ <;> rfl
        rw [hr]
        split
        · rename_i c
          rw [cons_ne_left (sureLook_ne_none _ _)]
          simp only [InO]
          exact Or.inr (by rw [if_pos c]; exact ih _ hm _)
        · rename_i c
          rw [cons_ne_right (sureLook_ne_none _ _)]
          simp only [InO]
          exact Or.inr (by rw [if_neg c]; exact ih _ hm _)
      · rcases rebuild_whole (fun c => hw (Or.inl c)) (fun p q c => hw (Or.inr ⟨p, q, c⟩)) _ with e | ⟨x, y, e⟩
        · rw [e]; trivial
        · rw [e]; trivial

theorem leO_cons_le {u v x y : NeedOrd} (hu : LeO u x) (hv : LeO v y) : LeO (consOrd u v) (NeedOrd.pair x y) := by
  unfold consOrd
  split
  · exact leO_none _
  · exact leO_pair_pair hu hv

/-- **`+look-ord` at an axis stays under a shape** that is above the need, answers the look whole (the axis is
not in the shape, as `+axe-in-need` reads it), and is not cells down to a `%lax` of the need on the way. -/
theorem leO_sureLook : ∀ (P n : NeedOrd) (a : Nat), LeO n P → InO P a → axIn P a = false → ¬ LaxOn P n a →
    LeO (sureLook a n) P
  | NeedOrd.none, n, a, _, hi, hx, _ => by simp [InO, axIn] at hi hx; omega
  | NeedOrd.lax _ _, n, a, _, hi, hx, _ => by simp [InO, axIn] at hi hx; omega
  | NeedOrd.this, n, a, _, _, _, _ => leO_this _
  | NeedOrd.both _ _, n, a, _, _, _, _ => leO_both _ _ _
  | NeedOrd.pair pp pq, n, a, hl, hi, hx, hlx => by
    simp only [axIn, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
    obtain ⟨h1, hx⟩ := hx
    simp only [InO] at hi
    have hi' := hi.resolve_left h1
    rw [sureLook_deep h1]
    cases n with
    | this => simp [LeO] at hl
    | both _ _ => simp [LeO] at hl
    | lax _ _ => exact absurd (by simp only [LaxOn]; omega) hlx
    | none =>
      show LeO (if cap a = 2 then consOrd (sureLook (mas a) NeedOrd.none) NeedOrd.none
        else consOrd NeedOrd.none (sureLook (mas a) NeedOrd.none)) _
      split
      · rename_i c
        rw [if_pos c] at hi' hx
        exact leO_cons_le (leO_sureLook pp _ _ (leO_none _) hi' hx (laxOn_none _ _)) (leO_none _)
      · rename_i c
        rw [if_neg c] at hi' hx
        exact leO_cons_le (leO_none _) (leO_sureLook pq _ _ (leO_none _) hi' hx (laxOn_none _ _))
    | pair p q =>
      simp only [LeO] at hl
      simp only [LaxOn, not_and] at hlx
      have hlx' := hlx (by omega)
      show LeO (if cap a = 2 then consOrd (sureLook (mas a) p) q else consOrd p (sureLook (mas a) q)) _
      split
      · rename_i c
        rw [if_pos c] at hi' hx hlx'
        exact leO_cons_le (leO_sureLook pp _ _ hl.1 hi' hx hlx') hl.2
      · rename_i c
        rw [if_neg c] at hi' hx hlx'
        exact leO_cons_le hl.1 (leO_sureLook pq _ _ hl.2 hi' hx hlx')

/-- **`+look-ord` at an axis makes no `%lax` on the way of another look.** -/
theorem laxOn_sureLook : ∀ (P n : NeedOrd) (b a : Nat), LaxOn P (sureLook b n) a → LaxOn P n a
  | NeedOrd.none, n, b, a, h => by simp [LaxOn] at h
  | NeedOrd.this, n, b, a, h => by simp [LaxOn] at h
  | NeedOrd.both _ _, n, b, a, h => by simp [LaxOn] at h
  | NeedOrd.lax _ _, n, b, a, h => by simp [LaxOn] at h
  | NeedOrd.pair pp pq, n, b, a, h => by
    by_cases hb : b ≤ 1
    · rw [sureLook_low hb] at h
      split at h
      · exact absurd h (laxOn_this _ _)
      · exact h
    · rw [sureLook_deep hb] at h
      cases n with
      | this =>
        rcases rebuild_whole (n := NeedOrd.this) (by simp) (by simp) _ with e | ⟨x, y, e⟩
        · rw [e] at h; exact absurd h (laxOn_this _ _)
        · rw [e] at h; exact absurd h (laxOn_both _ _ _ _)
      | both h1 t1 =>
        rcases rebuild_whole (n := NeedOrd.both h1 t1) (by simp) (by simp) _ with e | ⟨x, y, e⟩
        · rw [e] at h; exact absurd h (laxOn_this _ _)
        · rw [e] at h; exact absurd h (laxOn_both _ _ _ _)
      | lax h1 t1 =>
        rcases rebuild_whole (n := NeedOrd.lax h1 t1) (by simp) (by simp) _ with e | ⟨x, y, e⟩
        · rw [e] at h; exact absurd h (laxOn_this _ _)
        · rw [e] at h; exact absurd h (laxOn_both _ _ _ _)
      | none =>
        change LaxOn _ (if cap b = 2 then consOrd (sureLook (mas b) NeedOrd.none) NeedOrd.none
          else consOrd NeedOrd.none (sureLook (mas b) NeedOrd.none)) a at h
        exfalso
        split at h
        · rw [cons_ne_left (sureLook_ne_none _ _)] at h
          simp only [LaxOn] at h
          obtain ⟨-, h⟩ := h
          split at h
          · exact laxOn_none _ _ (laxOn_sureLook pp _ _ _ h)
          · exact h
        · rw [cons_ne_right (sureLook_ne_none _ _)] at h
          simp only [LaxOn] at h
          obtain ⟨-, h⟩ := h
          split at h
          · exact h
          · exact laxOn_none _ _ (laxOn_sureLook pq _ _ _ h)
      | pair p q =>
        change LaxOn _ (if cap b = 2 then consOrd (sureLook (mas b) p) q else consOrd p (sureLook (mas b) q)) a at h
        simp only [LaxOn]
        split at h
        · rw [cons_ne_left (sureLook_ne_none _ _)] at h
          simp only [LaxOn] at h
          refine ⟨h.1, ?_⟩
          obtain ⟨-, h⟩ := h
          split
          · rename_i c; rw [if_pos c] at h; exact laxOn_sureLook pp _ _ _ h
          · rename_i c; rw [if_neg c] at h; exact h
        · rw [cons_ne_right (sureLook_ne_none _ _)] at h
          simp only [LaxOn] at h
          refine ⟨h.1, ?_⟩
          obtain ⟨-, h⟩ := h
          split
          · rename_i c; rw [if_pos c] at h; exact h
          · rename_i c; rw [if_neg c] at h; exact laxOn_sureLook pq _ _ _ h

/-! ## 3. The fold of `+look-ord`, and (COVER) -/

/-- The fold of `+look-ord` over looks that the shape answers whole stays under the shape. -/
theorem leO_lookFold (P : NeedOrd) : ∀ (l : List Nat) (n t : NeedOrd), LeO n P →
    (∀ a ∈ l, a ≠ 1 → InO P a ∧ axIn P a = false ∧ ¬ LaxOn P n a) →
    l.foldlM Comp.lookStep n = some t → LeO t P
  | [], n, t, hl, _, e => by
    rw [List.foldlM_nil] at e
    cases e
    exact hl
  | a :: r, n, t, hl, hc, e => by
    rw [List.foldlM_cons] at e
    by_cases h1 : a = 1
    · have e1 : Comp.lookStep n a = some n := by unfold Comp.lookStep; rw [if_pos h1]
      rw [e1] at e
      exact leO_lookFold P r n t hl (fun b hb => hc b (List.mem_cons_of_mem _ hb)) e
    · by_cases h0 : a = 0
      · have e1 : Comp.lookStep n a = none := by unfold Comp.lookStep; rw [if_neg h1, if_pos h0]
        rw [e1] at e
        cases e
      · have e1 : Comp.lookStep n a = some (sureLook a n) := by
          unfold Comp.lookStep; rw [if_neg h1, if_neg h0]
        rw [e1] at e
        obtain ⟨c1, c2, c3⟩ := hc a List.mem_cons_self h1
        refine leO_lookFold P r _ t (leO_sureLook P n a hl c1 c2 c3) (fun b hb hb1 => ?_) e
        obtain ⟨d1, d2, d3⟩ := hc b (List.mem_cons_of_mem _ hb) hb1
        exact ⟨d1, d2, fun c => d3 (laxOn_sureLook P n a b c)⟩

theorem cokFold_none (less : Cape) (ned : Need) : ∀ l : List Nat, l.foldl (cokStep less ned) none = none
  | [] => rfl
  | _ :: r => by rw [List.foldl_cons]; exact cokFold_none less ned r

/-- A look that `+coerce-sure` keeps is a look of the entry that the cape does not know and that is not in the
shape. -/
theorem cokFold_mem (less : Cape) (ned : Need) : ∀ (l : List Nat) (acc s : LS),
    l.foldl (cokStep less ned) (some acc) = some s →
    ∀ y ∈ HoonSet.toList s, y ∈ HoonSet.toList acc ∨
      (y ∈ l ∧ y ≠ 0 ∧ axeInCape y less = false ∧ axeInNeedL y ned = some false)
  | [], acc, s, e, y, hy => by cases e; exact Or.inl hy
  | a :: r, acc, s, e, y, hy => by
    rw [List.foldl_cons] at e
    by_cases ha : a = 0
    · have e1 : cokStep less ned (some acc) a = none := by
        unfold cokStep axeInLessCape; simp [ha]
      rw [e1, cokFold_none] at e
      cases e
    · by_cases c : axeInCape a less = true
      · have e1 : cokStep less ned (some acc) a = some acc := by
          unfold cokStep axeInLessCape; simp [ha, c]
        rw [e1] at e
        rcases cokFold_mem less ned r acc s e y hy with h | h
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · cases hb : axeInNeedL a ned with
        | none =>
          have e1 : cokStep less ned (some acc) a = none := by
            unfold cokStep axeInLessCape; simp [ha, c, hb]
          rw [e1, cokFold_none] at e
          cases e
        | some b =>
          cases b with
          | true =>
            have e1 : cokStep less ned (some acc) a = some acc := by
              unfold cokStep axeInLessCape; simp [ha, c, hb]
            rw [e1] at e
            rcases cokFold_mem less ned r acc s e y hy with h | h
            · exact Or.inl h
            · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
          | false =>
            have e1 : cokStep less ned (some acc) a = some (HoonSet.put acc a) := by
              unfold cokStep axeInLessCape; simp [ha, c, hb]
            rw [e1] at e
            rcases cokFold_mem less ned r _ s e y hy with h | h
            · rcases (HoonSet.mem_put _ _ _).1 h with rfl | h
              · exact Or.inr ⟨List.mem_cons_self, ha, by simpa using c, hb⟩
              · exact Or.inl h
            · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- **(COVER) from three clauses on shapes**: the need is under the shape; the shape answers every look that
the cape does not know; no such look that `+coerce-lazy` keeps (the shape does not take the noun above it apart:
`axIn` is `|`) goes through a `%lax` of the need at a place down to which the shape is cells. -/
theorem cover_of {less : Cape} {ned : Need} {sur : Sure LS} (hn : noLax ned = true)
    (hle : LeO (needToOrd sur.ned) (needToOrd ned))
    (hin : ∀ a ∈ HoonSet.toList sur.lok, a ≠ 0 → axeInCape a less = false → InO (needToOrd ned) a)
    (hlx : ∀ a ∈ HoonSet.toList sur.lok, a ≠ 0 → axeInCape a less = false →
      axIn (needToOrd ned) a = false → ¬ LaxOn (needToOrd ned) (needToOrd sur.ned) a) :
    Cover less ned sur := by
  intro l hl t ht
  rw [coerceLok_eq] at hl
  have hm := cokFold_mem less ned _ _ _ hl
  refine leO_lookFold (needToOrd ned) (HoonSet.toList l) _ t hle (fun a ha _ => ?_) ht
  rcases hm a ha with h | ⟨h1, h2, h3, h4⟩
  · exact absurd h (HoonSet.mem_empty a)
  · rw [axeInNeedL_ord ned a hn] at h4
    have h5 : axIn (needToOrd ned) a = false := by simpa using h4
    exact ⟨hin a h1 h2 h3, h5, hlx a h1 h2 h3 h5⟩

end Formalization.SkaModel.Total
