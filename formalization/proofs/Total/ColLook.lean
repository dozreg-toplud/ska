import proofs.Total.ColCoerce

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (COVER) from three clauses on shapes

`Cover less ned sur` (`ColCoerce.lean`) is about the target of `+coerce-sure`: the need of an entry with the looks
that neither the cape nor the collapsed shape answers, made sure by `+look-ord`.  This file reduces it to three
clauses on the shape `P` of the registers and the shape `n` of the need (`cover_of`):

* `LeH n P`: the need is met from the shape, a cell of the shape that can be consed counting as its noun whole
  (`+whole-pre` conses it; master's order `LeO n P` is the case with no cons);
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
        · rename_i c; rw [ite_eq_left c] at h; exact inO_mono p p' _ h hl.1
        · rename_i c; rw [ite_eq_right c] at h; exact inO_mono q q' _ h hl.2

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
  rw [sureLook, dite_eq_left h]

theorem sureLook_deep {a : Nat} (h : ¬ a ≤ 1) (n : NeedOrd) :
    sureLook a n = ordRebuild n (if cap a = 2 then consOrd (sureLook (mas a) (ordHalves n).1) (ordHalves n).2
      else consOrd (ordHalves n).1 (sureLook (mas a) (ordHalves n).2)) := by
  rw [sureLook, dite_eq_right h]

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
  unfold consOrd; rw [ite_eq_right (fun c => h c.1)]

theorem cons_ne_right {u v : NeedOrd} (h : v ≠ NeedOrd.none) : consOrd u v = NeedOrd.pair u v := by
  unfold consOrd; rw [ite_eq_right (fun c => h c.2)]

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
          exact Or.inr (by rw [ite_eq_left c]; exact ih _ hm _)
        · rename_i c
          rw [cons_ne_right (sureLook_ne_none _ _)]
          simp only [InO]
          exact Or.inr (by rw [ite_eq_right c]; exact ih _ hm _)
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
        rw [ite_eq_left c] at hi' hx
        exact leO_cons_le (leO_sureLook pp _ _ (leO_none _) hi' hx (laxOn_none _ _)) (leO_none _)
      · rename_i c
        rw [ite_eq_right c] at hi' hx
        exact leO_cons_le (leO_none _) (leO_sureLook pq _ _ (leO_none _) hi' hx (laxOn_none _ _))
    | pair p q =>
      simp only [LeO] at hl
      simp only [LaxOn, not_and] at hlx
      have hlx' := hlx (by omega)
      show LeO (if cap a = 2 then consOrd (sureLook (mas a) p) q else consOrd p (sureLook (mas a) q)) _
      split
      · rename_i c
        rw [ite_eq_left c] at hi' hx hlx'
        exact leO_cons_le (leO_sureLook pp _ _ hl.1 hi' hx hlx') hl.2
      · rename_i c
        rw [ite_eq_right c] at hi' hx hlx'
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
          · rename_i c; rw [ite_eq_left c] at h; exact laxOn_sureLook pp _ _ _ h
          · rename_i c; rw [ite_eq_right c] at h; exact h
        · rw [cons_ne_right (sureLook_ne_none _ _)] at h
          simp only [LaxOn] at h
          refine ⟨h.1, ?_⟩
          obtain ⟨-, h⟩ := h
          split
          · rename_i c; rw [ite_eq_left c] at h; exact h
          · rename_i c; rw [ite_eq_right c] at h; exact laxOn_sureLook pq _ _ _ h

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
    · have e1 : Comp.lookStep n a = some n := by unfold Comp.lookStep; rw [ite_eq_left h1]
      rw [e1] at e
      exact leO_lookFold P r n t hl (fun b hb => hc b (List.mem_cons_of_mem _ hb)) e
    · by_cases h0 : a = 0
      · have e1 : Comp.lookStep n a = none := by unfold Comp.lookStep; rw [ite_eq_right h1, ite_eq_left h0]
        rw [e1] at e
        cases e
      · have e1 : Comp.lookStep n a = some (sureLook a n) := by
          unfold Comp.lookStep; rw [ite_eq_right h1, ite_eq_right h0]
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

/-! ## `+lax-open` and the looks -/

theorem leO_consNeed {a b : Need} {P Q : NeedOrd} (ha : LeO (needToOrd a) P) (hb : LeO (needToOrd b) Q) :
    LeO (needToOrd (consNeed a b)) (NeedOrd.pair P Q) := by
  unfold consNeed
  split
  · simp [needToOrd]
  · simp only [needToOrd, LeO]; exact ⟨ha, hb⟩

theorem laxOn_consNeed {a b : Need} {P Q : NeedOrd} {x : Nat}
    (h : LaxOn (NeedOrd.pair P Q) (needToOrd (consNeed a b)) x) :
    1 < x ∧ (if cap x = 2 then LaxOn P (needToOrd a) (mas x) else LaxOn Q (needToOrd b) (mas x)) := by
  unfold consNeed at h
  split at h
  · simp [needToOrd, LaxOn] at h
  · simpa only [needToOrd, LaxOn] using h

/-- One look of `+lax-open` keeps the need under the shape. -/
theorem leO_laxOpenPath (ned tgt : Need) (axe : Nat) (lop : List Pole)
    (hl : LeO (needToOrd tgt) (needToOrd ned)) :
    LeO (needToOrd (laxOpenPath ned tgt axe lop).1) (needToOrd ned) := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact hl
  | case2 p q g r h t axe lop _ _ kl ih =>
    simp only [needToOrd, LeO] at hl
    exact leO_consNeed (ih hl.1) hl.2
  | case3 p q g r h t axe lop _ _ kl ih =>
    simp only [needToOrd, LeO] at hl
    exact leO_consNeed hl.1 (ih hl.2)
  | case4 => exact hl
  | case5 p q tp tq axe lop _ _ kl ih =>
    simp only [needToOrd, LeO] at hl
    exact leO_consNeed (ih hl.1) hl.2
  | case6 p q tp tq axe lop _ _ kl ih =>
    simp only [needToOrd, LeO] at hl
    exact leO_consNeed hl.1 (ih hl.2)
  | case7 => exact hl

/-- **One look of `+lax-open` opens its way**: behind it the look goes through no `%lax` of the need at a place
down to which the shape is cells. -/
theorem laxOn_laxOpenPath_self (ned tgt : Need) (axe : Nat) (lop : List Pole) :
    ¬ LaxOn (needToOrd ned) (needToOrd (laxOpenPath ned tgt axe lop).1) axe := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 p q g r h t axe lop hle => simp only [needToOrd, LaxOn]; omega
  | case2 p q g r h t axe lop _ hc kl ih =>
    intro hl
    have h2 := (laxOn_consNeed hl).2
    rw [ite_eq_left hc] at h2
    exact ih h2
  | case3 p q g r h t axe lop _ hc kl ih =>
    intro hl
    have h2 := (laxOn_consNeed hl).2
    rw [ite_eq_right hc] at h2
    exact ih h2
  | case4 p q tp tq axe lop hle => simp only [needToOrd, LaxOn]; intro hl; omega
  | case5 p q tp tq axe lop _ hc kl ih =>
    intro hl
    have h2 := (laxOn_consNeed hl).2
    rw [ite_eq_left hc] at h2
    exact ih h2
  | case6 p q tp tq axe lop _ hc kl ih =>
    intro hl
    have h2 := (laxOn_consNeed hl).2
    rw [ite_eq_right hc] at h2
    exact ih h2
  | case7 ned tgt axe lop hx1 hx2 =>
    intro hl
    cases ned <;> cases tgt <;> simp [needToOrd, LaxOn] at hl
    all_goals first | exact hx1 _ _ _ _ _ _ rfl rfl | exact hx2 _ _ _ _ rfl rfl

/-- One look of `+lax-open` closes no way that was open: a look that went through no `%lax` goes through none
behind it. -/
theorem laxOn_laxOpenPath_keep (ned tgt : Need) (axe : Nat) (lop : List Pole) :
    ∀ b, ¬ LaxOn (needToOrd ned) (needToOrd tgt) b →
      ¬ LaxOn (needToOrd ned) (needToOrd (laxOpenPath ned tgt axe lop).1) b := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact fun b hn => hn
  | case2 p q g r h t axe lop _ hc kl ih =>
    intro b hn hl
    exact hn (by simp only [needToOrd, LaxOn]; exact (laxOn_consNeed hl).1)
  | case3 p q g r h t axe lop _ hc kl ih =>
    intro b hn hl
    exact hn (by simp only [needToOrd, LaxOn]; exact (laxOn_consNeed hl).1)
  | case4 => exact fun b hn => hn
  | case5 p q tp tq axe lop _ hc kl ih =>
    intro b hn hl
    obtain ⟨h1, h2⟩ := laxOn_consNeed hl
    by_cases hb : cap b = 2
    · rw [ite_eq_left hb] at h2
      exact ih (mas b) (fun h3 => hn (by simp only [needToOrd, LaxOn]; exact ⟨h1, by rw [ite_eq_left hb]; exact h3⟩)) h2
    · rw [ite_eq_right hb] at h2
      exact hn (by simp only [needToOrd, LaxOn]; exact ⟨h1, by rw [ite_eq_right hb]; exact h2⟩)
  | case6 p q tp tq axe lop _ hc kl ih =>
    intro b hn hl
    obtain ⟨h1, h2⟩ := laxOn_consNeed hl
    by_cases hb : cap b = 2
    · rw [ite_eq_left hb] at h2
      exact hn (by simp only [needToOrd, LaxOn]; exact ⟨h1, by rw [ite_eq_left hb]; exact h2⟩)
    · rw [ite_eq_right hb] at h2
      exact ih (mas b) (fun h3 => hn (by simp only [needToOrd, LaxOn]; exact ⟨h1, by rw [ite_eq_right hb]; exact h3⟩)) h2
  | case7 => exact fun b hn => hn

theorem leO_laxOpenFold (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole),
    LeO (needToOrd acc.1) (needToOrd ned) →
    LeO (needToOrd (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1) (needToOrd ned)
  | [], _, h => h
  | a :: l, acc, h => by
    rw [List.foldl_cons]
    exact leO_laxOpenFold ned l _ (leO_laxOpenPath ned acc.1 a acc.2 h)

theorem laxOn_laxOpenFold (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole) (D : Nat → Prop),
    (∀ b, D b → ¬ LaxOn (needToOrd ned) (needToOrd acc.1) b) →
    ∀ b, (D b ∨ b ∈ lok) →
      ¬ LaxOn (needToOrd ned) (needToOrd (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1) b
  | [], _, _, h, b, hb => h b (hb.resolve_right (by simp))
  | a :: l, acc, D, h, b, hb => by
    rw [List.foldl_cons]
    refine laxOn_laxOpenFold ned l _ (fun x => D x ∨ x = a) (fun x hx => ?_) b ?_
    · rcases hx with hx | rfl
      · exact laxOn_laxOpenPath_keep ned acc.1 a acc.2 x (h x hx)
      · exact laxOn_laxOpenPath_self ned acc.1 x acc.2
    · rcases hb with hb | hb
      · exact Or.inl (Or.inl hb)
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hb

/-- **`+lax-open` keeps the need under the shape.** -/
theorem leO_laxOpen (ned tgt : Need) (lok : List Nat) (h : LeO (needToOrd tgt) (needToOrd ned)) :
    LeO (needToOrd (laxOpen ned tgt lok).1) (needToOrd ned) := leO_laxOpenFold ned lok (tgt, []) h

/-- **(LAX-LOOK) behind `+lax-open`** (change (A)): no look of the list goes through a `%lax` of the opened need at a
place down to which the shape is cells.  The need that `+run` hands back need not have this; `+lax-open` makes it
so. -/
theorem laxOn_laxOpen (ned tgt : Need) (lok : List Nat) : ∀ b ∈ lok,
    ¬ LaxOn (needToOrd ned) (needToOrd (laxOpen ned tgt lok).1) b :=
  fun b hb => laxOn_laxOpenFold ned lok (tgt, []) (fun _ => False) (fun _ h => h.elim) b (Or.inr hb)

/-! ## The shape with conses

`+whole-pre` conses a cell of the shape that the target wants whole, so (COVER) is in the order `LeH`: it is
master's order under `UpO` of the shape (`leH_iff_up`, `CoWhole.lean`), the shape with a `%both` for every cell
that can be consed.  The three clauses of the shape carry over to `UpO` of it. -/

/-- A look that the shape answers is answered by the shape with conses. -/
theorem inO_up : ∀ (s : NeedOrd) (a : Nat), InO s a → InO (UpO s) a
  | NeedOrd.pair p q, a, h => by
    by_cases hf : (FullO p && FullO q) = true
    · rw [upO_pair_full hf]; simp [InO]
    · rw [upO_pair_not hf]
      simp only [InO] at h ⊢
      refine h.imp id fun h2 => ?_
      by_cases c : cap a = 2
      · rw [ite_eq_left c] at h2 ⊢; exact inO_up p _ h2
      · rw [ite_eq_right c] at h2 ⊢; exact inO_up q _ h2
  | NeedOrd.none, a, h => by simpa only [UpO] using h
  | NeedOrd.this, a, h => by simpa only [UpO] using h
  | NeedOrd.both _ _, a, h => by simpa only [UpO] using h
  | NeedOrd.lax p q, a, h => by simp only [UpO, InO] at h ⊢; exact h

/-- The shape after conses answers the looks that the shape answered. -/
theorem BothUp.inO {s s' : NeedOrd} (h : BothUp s s') : ∀ a : Nat, InO s a → InO s' a := by
  induction h with
  | refl s => exact fun _ => id
  | both p q a b => exact fun _ _ => by simp [InO]
  | @pair p q p' q' hp hq ihp ihq =>
    intro a ha
    simp only [InO] at ha ⊢
    refine ha.imp id fun h2 => ?_
    by_cases c : cap a = 2
    · rw [ite_eq_left c] at h2 ⊢; exact ihp _ h2
    · rw [ite_eq_right c] at h2 ⊢; exact ihq _ h2

/-- `+axe-in-need` reads the shape with conses as it reads the shape. -/
theorem axIn_up : ∀ (s : NeedOrd) (a : Nat), axIn (UpO s) a = axIn s a
  | NeedOrd.pair p q, a => by
    by_cases hf : (FullO p && FullO q) = true
    · rw [upO_pair_full hf]; simp only [axIn]
    · rw [upO_pair_not hf]; simp only [axIn]; rw [axIn_up p, axIn_up q]
  | NeedOrd.none, a => by simp only [UpO]
  | NeedOrd.this, a => by simp only [UpO]
  | NeedOrd.both _ _, a => by simp only [UpO]
  | NeedOrd.lax p q, a => by simp only [UpO, axIn]

/-- The shape with conses is cells down to a `%lax` of the need only where the shape is. -/
theorem laxOn_up : ∀ (P n : NeedOrd) (a : Nat), LaxOn (UpO P) n a → LaxOn P n a
  | NeedOrd.pair pp pq, n, a, h => by
    by_cases hf : (FullO pp && FullO pq) = true
    · rw [upO_pair_full hf] at h
      cases n <;> simp [LaxOn] at h
    · rw [upO_pair_not hf] at h
      cases n with
      | lax x y => simpa only [LaxOn] using h
      | pair p q =>
        simp only [LaxOn] at h ⊢
        refine ⟨h.1, ?_⟩
        have h2 := h.2
        by_cases c : cap a = 2
        · rw [ite_eq_left c] at h2 ⊢; exact laxOn_up pp p _ h2
        · rw [ite_eq_right c] at h2 ⊢; exact laxOn_up pq q _ h2
      | none => simp [LaxOn] at h
      | this => simp [LaxOn] at h
      | both _ _ => simp [LaxOn] at h
  | NeedOrd.none, n, a, h => by cases n <;> simp [UpO, LaxOn] at h
  | NeedOrd.this, n, a, h => by cases n <;> simp [UpO, LaxOn] at h
  | NeedOrd.both _ _, n, a, h => by cases n <;> simp [UpO, LaxOn] at h
  | NeedOrd.lax _ _, n, a, h => by cases n <;> simp [UpO, LaxOn] at h

/-- One look of `+lax-open` keeps the need under the shape with conses. -/
theorem leO_laxOpenPath_up (ned tgt : Need) (axe : Nat) (lop : List Pole)
    (hl : LeO (needToOrd tgt) (UpO (needToOrd ned))) :
    LeO (needToOrd (laxOpenPath ned tgt axe lop).1) (UpO (needToOrd ned)) := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact hl
  | case2 p q g r h t axe lop _ _ kl ih =>
    simp only [needToOrd] at hl ⊢
    by_cases hf : (FullO (needToOrd p) && FullO (needToOrd q)) = true
    · rw [upO_pair_full hf]; exact leO_both _ _ _
    · rw [upO_pair_not hf] at hl ⊢
      simp only [LeO] at hl
      exact leO_consNeed (ih hl.1) hl.2
  | case3 p q g r h t axe lop _ _ kl ih =>
    simp only [needToOrd] at hl ⊢
    by_cases hf : (FullO (needToOrd p) && FullO (needToOrd q)) = true
    · rw [upO_pair_full hf]; exact leO_both _ _ _
    · rw [upO_pair_not hf] at hl ⊢
      simp only [LeO] at hl
      exact leO_consNeed hl.1 (ih hl.2)
  | case4 => exact hl
  | case5 p q tp tq axe lop _ _ kl ih =>
    simp only [needToOrd] at hl ⊢
    by_cases hf : (FullO (needToOrd p) && FullO (needToOrd q)) = true
    · rw [upO_pair_full hf]; exact leO_both _ _ _
    · rw [upO_pair_not hf] at hl ⊢
      simp only [LeO] at hl
      exact leO_consNeed (ih hl.1) hl.2
  | case6 p q tp tq axe lop _ _ kl ih =>
    simp only [needToOrd] at hl ⊢
    by_cases hf : (FullO (needToOrd p) && FullO (needToOrd q)) = true
    · rw [upO_pair_full hf]; exact leO_both _ _ _
    · rw [upO_pair_not hf] at hl ⊢
      simp only [LeO] at hl
      exact leO_consNeed hl.1 (ih hl.2)
  | case7 => exact hl

theorem leO_laxOpenFold_up (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole),
    LeO (needToOrd acc.1) (UpO (needToOrd ned)) →
    LeO (needToOrd (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1) (UpO (needToOrd ned))
  | [], _, h => h
  | a :: l, acc, h => by
    rw [List.foldl_cons]
    exact leO_laxOpenFold_up ned l _ (leO_laxOpenPath_up ned acc.1 a acc.2 h)

/-- **`+lax-open` keeps the need under the shape with conses.** -/
theorem leO_laxOpen_up (ned tgt : Need) (lok : List Nat) (h : LeO (needToOrd tgt) (UpO (needToOrd ned))) :
    LeO (needToOrd (laxOpen ned tgt lok).1) (UpO (needToOrd ned)) := leO_laxOpenFold_up ned lok (tgt, []) h

/-- **(COVER) from two clauses on shapes**: the need is met from the shape, a cell of the shape that can be
consed counting as its noun whole (`LeH`); the shape answers every look that the cape does not know.  That no
look that `+coerce-lazy` keeps goes through a `%lax` of the need at a place down to which the shape is cells is
`laxOn_laxOpen`. -/
theorem cover_of {less : Cape} {ned : Need} {sur : Sure LS} (hn : noLax ned = true)
    (hle : LeH (needToOrd sur.ned) (needToOrd ned))
    (hin : ∀ a ∈ HoonSet.toList sur.lok, a ≠ 0 → axeInCape a less = false → InO (needToOrd ned) a) :
    Cover less ned sur := by
  intro l hl t ht
  have hl0 := hl
  rw [coerceLok_eq] at hl
  have hm := cokFold_mem less ned _ _ _ hl
  simp only [mem_looks] at hm
  rw [leH_iff_up]
  refine leO_lookFold (UpO (needToOrd ned)) (looks l) _ t
    (leO_laxOpen_up ned sur.ned _ ((leH_iff_up _ _).1 hle)) (fun a ha _ => ?_) ht
  rcases hm a ((mem_looks _ _).1 ha) with h | ⟨h1, h2, h3, h4⟩
  · exact absurd h (HoonSet.mem_empty a)
  · rw [axeInNeedL_ord ned a hn] at h4
    have h5 : axIn (needToOrd ned) a = false := by simpa using h4
    exact ⟨inO_up _ _ (hin a h1 h2 h3), by rw [axIn_up]; exact h5,
      fun c => laxOn_laxOpen ned sur.ned _ a ha (laxOn_up _ _ _ c)⟩

end Formalization.SkaModel.Total
