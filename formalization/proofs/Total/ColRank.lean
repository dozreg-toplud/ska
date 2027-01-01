import proofs.Total.LaxOrd
import proofs.Model.Ska.ShapeCollapse
import proofs.Total.MsgLore

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The rank that `+uni-need-ord` raises

The loop of `+inter2-collapse` (Hoon `++  inter2-collapse`, model `fixLoop`) runs `+inter2-fix-round` until the
tree stops changing.  A round is INFLATIONARY at every node: the new shape of a node is a fold of `+uni-need-ord`
from `(uni-need-ord parent sure)`.  So the loop ends when `+uni-need-ord` raises a bounded measure whenever it
changes a shape.  With `%lax` the order of `+uni-need-ord` has longer chains than a weight with
`%none` 0 and `%this` 1 allows: a `%lax` gives way to `%this`, and `%this`
to a `%both`, so at depth 1 the chain

  `none, lax(n n), lax(n t), lax(t t), this, both(n n), both(n t), both(t t)`

has 7 steps.  The rank `rk s d` of a shape `s` of depth at most `d`:

* `%none` 0;
* `[%lax h t]` `1 + rk h + rk t` (at most `1 + 2 * hB`);
* `%this` `2 + 2 * hB` (above every `%lax`);
* `[p q]` `2 + rk p + rk q` (above the `%lax` of smaller parts);
* `[%both h t]` `3 + 2 * hB + rk h + rk t` (above `%this`, every `%lax`, and the pair of smaller parts);

where `hB` is the bound of the depth below: `hB 0 = 1`, `hB (d + 1) = 3 + 4 * hB d`.

* `uni_rank`: for shapes in normal form (`NormO`) of depth at most `d`, `uniOrd a w` (in both orders) has depth at
  most `d`, and each argument is below it in the rank, EQUAL in rank only when the product is that argument (`Up`).
* `dn_msgOrd`: `+msg-need-ord` keeps the normal form and does not deepen (`DN d`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-- The most rank of a shape of depth at most `d`. -/
def hB : Nat → Nat
  | 0 => 1
  | d + 1 => 3 + 4 * hB d

/-- The rank of a shape of depth at most `d`. -/
def rk : NeedOrd → Nat → Nat
  | NeedOrd.none, _ => 0
  | NeedOrd.this, 0 => 1
  | NeedOrd.this, d + 1 => 2 + 2 * hB d
  | NeedOrd.lax _ _, 0 => 1
  | NeedOrd.lax h t, d + 1 => 1 + rk h d + rk t d
  | NeedOrd.pair _ _, 0 => 1
  | NeedOrd.pair p q, d + 1 => 2 + rk p d + rk q d
  | NeedOrd.both _ _, 0 => 1
  | NeedOrd.both h t, d + 1 => 3 + 2 * hB d + rk h d + rk t d

/-! ## Depth -/

theorem dep_pair_iff {p q : NeedOrd} {d : Nat} :
    ordDepth (NeedOrd.pair p q) ≤ d + 1 ↔ ordDepth p ≤ d ∧ ordDepth q ≤ d := by
  simp only [ordDepth]
  exact ⟨fun h => Nat.max_le.mp (Nat.le_of_succ_le_succ h), fun h => Nat.succ_le_succ (Nat.max_le.mpr h)⟩

theorem dep_both_iff {p q : NeedOrd} {d : Nat} :
    ordDepth (NeedOrd.both p q) ≤ d + 1 ↔ ordDepth p ≤ d ∧ ordDepth q ≤ d := by
  simp only [ordDepth]
  exact ⟨fun h => Nat.max_le.mp (Nat.le_of_succ_le_succ h), fun h => Nat.succ_le_succ (Nat.max_le.mpr h)⟩

theorem dep_lax_iff {p q : NeedOrd} {d : Nat} :
    ordDepth (NeedOrd.lax p q) ≤ d + 1 ↔ ordDepth p ≤ d ∧ ordDepth q ≤ d := by
  simp only [ordDepth]
  exact ⟨fun h => Nat.max_le.mp (Nat.le_of_succ_le_succ h), fun h => Nat.succ_le_succ (Nat.max_le.mpr h)⟩

theorem one_le_pair (p q : NeedOrd) : 1 ≤ ordDepth (NeedOrd.pair p q) := by simp only [ordDepth]; omega
theorem one_le_both (p q : NeedOrd) : 1 ≤ ordDepth (NeedOrd.both p q) := by simp only [ordDepth]; omega
theorem one_le_lax (p q : NeedOrd) : 1 ≤ ordDepth (NeedOrd.lax p q) := by simp only [ordDepth]; omega

theorem dsucc {x : NeedOrd} {d : Nat} (hx : 1 ≤ ordDepth x) (h : ordDepth x ≤ d) : ∃ d', d = d' + 1 :=
  ⟨d - 1, by omega⟩

theorem dep_none (d : Nat) : ordDepth NeedOrd.none ≤ d := by simp only [ordDepth]; exact Nat.zero_le _
theorem dep_this (d : Nat) : ordDepth NeedOrd.this ≤ d := by simp only [ordDepth]; exact Nat.zero_le _

/-! ## The rank -/

theorem rk_none (d : Nat) : rk NeedOrd.none d = 0 := by simp only [rk]

theorem rk_le : ∀ (x : NeedOrd) (d : Nat), ordDepth x ≤ d → rk x d ≤ hB d
  | NeedOrd.none, d, _ => by rw [rk_none]; exact Nat.zero_le _
  | NeedOrd.this, 0, _ => by simp only [rk, hB]; omega
  | NeedOrd.this, d + 1, _ => by simp only [rk, hB]; omega
  | NeedOrd.lax h t, 0, hd => by have := one_le_lax h t; omega
  | NeedOrd.lax h t, d + 1, hd => by
    have a := rk_le h d (dep_lax_iff.1 hd).1
    have b := rk_le t d (dep_lax_iff.1 hd).2
    simp only [rk, hB]; omega
  | NeedOrd.pair h t, 0, hd => by have := one_le_pair h t; omega
  | NeedOrd.pair h t, d + 1, hd => by
    have a := rk_le h d (dep_pair_iff.1 hd).1
    have b := rk_le t d (dep_pair_iff.1 hd).2
    simp only [rk, hB]; omega
  | NeedOrd.both h t, 0, hd => by have := one_le_both h t; omega
  | NeedOrd.both h t, d + 1, hd => by
    have a := rk_le h d (dep_both_iff.1 hd).1
    have b := rk_le t d (dep_both_iff.1 hd).2
    simp only [rk, hB]; omega

theorem rk_zero {x : NeedOrd} {d : Nat} (h : rk x d = 0) : x = NeedOrd.none := by
  cases x <;> cases d <;> simp only [rk] at h <;> first | rfl | omega

/-- `u` is `a`, or above it in the rank. -/
def Up (d : Nat) (a u : NeedOrd) : Prop := rk a d ≤ rk u d ∧ (rk u d ≤ rk a d → u = a)

theorem Up.refl (d : Nat) (a : NeedOrd) : Up d a a := ⟨Nat.le_refl _, fun _ => rfl⟩

theorem Up.trans {d : Nat} {a b c : NeedOrd} (h1 : Up d a b) (h2 : Up d b c) : Up d a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun h => by
    have e : c = b := h2.2 (Nat.le_trans h h1.1)
    rw [e] at h ⊢; exact h1.2 h⟩

theorem up_none (d : Nat) (w : NeedOrd) : Up d NeedOrd.none w :=
  ⟨by rw [rk_none]; exact Nat.zero_le _, fun h => rk_zero (Nat.le_zero.mp (by rw [rk_none] at h; exact h))⟩

theorem Up.eq_none {d : Nat} {a u : NeedOrd} (h : Up d a u) (e : u = NeedOrd.none) : a = NeedOrd.none := by
  have := h.1; rw [e, rk_none] at this; exact rk_zero (Nat.le_zero.mp this)

theorem up_both {d : Nat} {h t x y : NeedOrd} (hx : Up d h x) (hy : Up d t y) :
    Up (d + 1) (NeedOrd.both h t) (NeedOrd.both x y) := by
  have := hx.1; have := hy.1
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle
  rw [hx.2 (by omega), hy.2 (by omega)]

theorem up_pair {d : Nat} {h t x y : NeedOrd} (hx : Up d h x) (hy : Up d t y) :
    Up (d + 1) (NeedOrd.pair h t) (NeedOrd.pair x y) := by
  have := hx.1; have := hy.1
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle
  rw [hx.2 (by omega), hy.2 (by omega)]

theorem up_lax {d : Nat} {h t x y : NeedOrd} (hx : Up d h x) (hy : Up d t y) :
    Up (d + 1) (NeedOrd.lax h t) (NeedOrd.lax x y) := by
  have := hx.1; have := hy.1
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle
  rw [hx.2 (by omega), hy.2 (by omega)]

theorem up_pair_both {d : Nat} {p q x y : NeedOrd} (hx : Up d p x) (hy : Up d q y) :
    Up (d + 1) (NeedOrd.pair p q) (NeedOrd.both x y) := by
  have := hx.1; have := hy.1
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle; omega

theorem up_lax_pair {d : Nat} {h t x y : NeedOrd} (hx : Up d h x) (hy : Up d t y) :
    Up (d + 1) (NeedOrd.lax h t) (NeedOrd.pair x y) := by
  have := hx.1; have := hy.1
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle; omega

theorem up_lax_this {d : Nat} {h t : NeedOrd} (dh : ordDepth h ≤ d) (dt : ordDepth t ≤ d) :
    Up (d + 1) (NeedOrd.lax h t) NeedOrd.this := by
  have := rk_le h d dh; have := rk_le t d dt
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle; omega

theorem up_lax_both {d : Nat} {h t : NeedOrd} (x y : NeedOrd) (dh : ordDepth h ≤ d) (dt : ordDepth t ≤ d) :
    Up (d + 1) (NeedOrd.lax h t) (NeedOrd.both x y) := by
  have := rk_le h d dh; have := rk_le t d dt
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle; omega

theorem up_this_both (d : Nat) (x y : NeedOrd) : Up (d + 1) NeedOrd.this (NeedOrd.both x y) := by
  refine ⟨by simp only [rk]; omega, fun hle => ?_⟩
  simp only [rk] at hle; omega

/-! ## The cases of `+uni-need-ord` -/

theorem uni_same (a : NeedOrd) : uniOrd a a = a := by rw [uniOrd.eq_def, ite_eq_left rfl]

theorem uni_this_pair (p q : NeedOrd) : uniOrd NeedOrd.this (NeedOrd.pair p q) = NeedOrd.both p q := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_pair_this (p q : NeedOrd) : uniOrd (NeedOrd.pair p q) NeedOrd.this = NeedOrd.both p q := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_this_both (p q : NeedOrd) : uniOrd NeedOrd.this (NeedOrd.both p q) = NeedOrd.both p q := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_both_this (p q : NeedOrd) : uniOrd (NeedOrd.both p q) NeedOrd.this = NeedOrd.both p q := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_this_lax (p q : NeedOrd) : uniOrd NeedOrd.this (NeedOrd.lax p q) = NeedOrd.this := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_lax_this (p q : NeedOrd) : uniOrd (NeedOrd.lax p q) NeedOrd.this = NeedOrd.this := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_both_lax (h t p q : NeedOrd) : uniOrd (NeedOrd.both h t) (NeedOrd.lax p q) = NeedOrd.both h t := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_lax_both (h t p q : NeedOrd) : uniOrd (NeedOrd.lax p q) (NeedOrd.both h t) = NeedOrd.both h t := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_pair_both (p q h t : NeedOrd) :
    uniOrd (NeedOrd.pair p q) (NeedOrd.both h t) = uniBoth (uniOrd p h) (uniOrd q t) := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_both_pair (p q h t : NeedOrd) :
    uniOrd (NeedOrd.both h t) (NeedOrd.pair p q) = uniBoth (uniOrd h p) (uniOrd t q) := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_pair_lax (p q h t : NeedOrd) :
    uniOrd (NeedOrd.pair p q) (NeedOrd.lax h t) = consOrd (uniOrd h p) (uniOrd t q) := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_lax_pair (p q h t : NeedOrd) :
    uniOrd (NeedOrd.lax h t) (NeedOrd.pair p q) = consOrd (uniOrd h p) (uniOrd t q) := by
  rw [uniOrd, ite_eq_right (by simp)]
theorem uni_both_both {h t h' t' : NeedOrd} (e : NeedOrd.both h t ≠ NeedOrd.both h' t') :
    uniOrd (NeedOrd.both h t) (NeedOrd.both h' t') = uniBoth (uniOrd h h') (uniOrd t t') := by
  rw [uniOrd, ite_eq_right e]
theorem uni_pair_pair {h t h' t' : NeedOrd} (e : NeedOrd.pair h t ≠ NeedOrd.pair h' t') :
    uniOrd (NeedOrd.pair h t) (NeedOrd.pair h' t') = consOrd (uniOrd h h') (uniOrd t t') := by
  rw [uniOrd, ite_eq_right e]
theorem uni_lax_lax {h t h' t' : NeedOrd} (e : NeedOrd.lax h t ≠ NeedOrd.lax h' t') :
    uniOrd (NeedOrd.lax h t) (NeedOrd.lax h' t') = NeedOrd.lax (uniOrd h h') (uniOrd t t') := by
  rw [uniOrd, ite_eq_right e]

theorem cons_pair_of {x y : NeedOrd} (h : ¬(x = NeedOrd.none ∧ y = NeedOrd.none)) :
    consOrd x y = NeedOrd.pair x y := by unfold consOrd; rw [ite_eq_right h]

theorem uniBoth_of {x y : NeedOrd} (h : ¬(x = NeedOrd.none ∧ y = NeedOrd.none)) :
    uniBoth x y = NeedOrd.both x y := by unfold uniBoth; rw [cons_pair_of h]

/-- What `uni_rank` says of a product `u` of `a` and `w`. -/
structure UniP (d : Nat) (a w u : NeedOrd) : Prop where
  dep : ordDepth u ≤ d
  upa : Up d a u
  upw : Up d w u

/-- **`+uni-need-ord` raises the rank of each argument that it changes**, and does not deepen; in both orders. -/
theorem uni_rank : ∀ (a w : NeedOrd) (d : Nat), NormO a → NormO w → ordDepth a ≤ d → ordDepth w ≤ d →
    UniP d a w (uniOrd a w) ∧ UniP d a w (uniOrd w a) := by
  intro a
  induction a with
  | none =>
    intro w d _ _ _ hwd
    rw [uni_none_l, uni_none_r]
    exact ⟨⟨hwd, up_none d w, Up.refl _ _⟩, ⟨hwd, up_none d w, Up.refl _ _⟩⟩
  | this =>
    intro w d _ hw had hwd
    cases w with
    | none =>
      rw [uni_none_l, uni_none_r]
      exact ⟨⟨had, Up.refl _ _, up_none d _⟩, ⟨had, Up.refl _ _, up_none d _⟩⟩
    | this => rw [uni_same]; exact ⟨⟨had, Up.refl _ _, Up.refl _ _⟩, ⟨had, Up.refl _ _, Up.refl _ _⟩⟩
    | pair p q =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_pair p q) hwd
      rw [uni_this_pair, uni_pair_this]
      have P : UniP (d' + 1) NeedOrd.this (NeedOrd.pair p q) (NeedOrd.both p q) :=
        ⟨dep_both_iff.2 (dep_pair_iff.1 hwd), up_this_both _ _ _, up_pair_both (Up.refl _ _) (Up.refl _ _)⟩
      exact ⟨P, P⟩
    | both p q =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_both p q) hwd
      rw [uni_this_both, uni_both_this]
      have P : UniP (d' + 1) NeedOrd.this (NeedOrd.both p q) (NeedOrd.both p q) :=
        ⟨hwd, up_this_both _ _ _, Up.refl _ _⟩
      exact ⟨P, P⟩
    | lax p q =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_lax p q) hwd
      rw [uni_this_lax, uni_lax_this]
      have P : UniP (d' + 1) NeedOrd.this (NeedOrd.lax p q) NeedOrd.this :=
        ⟨had, Up.refl _ _, up_lax_this (dep_lax_iff.1 hwd).1 (dep_lax_iff.1 hwd).2⟩
      exact ⟨P, P⟩
  | both h t ihh iht =>
    intro w d ha hw had hwd
    obtain ⟨d', rfl⟩ := dsucc (one_le_both h t) had
    obtain ⟨dh, dt⟩ := dep_both_iff.1 had
    simp only [NormO] at ha
    cases w with
    | none =>
      rw [uni_none_l, uni_none_r]
      exact ⟨⟨had, Up.refl _ _, up_none _ _⟩, ⟨had, Up.refl _ _, up_none _ _⟩⟩
    | this =>
      rw [uni_this_both, uni_both_this]
      exact ⟨⟨had, Up.refl _ _, up_this_both _ _ _⟩, ⟨had, Up.refl _ _, up_this_both _ _ _⟩⟩
    | pair p q =>
      obtain ⟨dp, dq⟩ := dep_pair_iff.1 hwd
      simp only [NormO] at hw
      have n1 := ihh p d' ha.1 hw.2.1 dh dp
      have n2 := iht q d' ha.2 hw.2.2 dt dq
      rw [uni_both_pair, uni_pair_both]
      rw [uniBoth_of (fun e => hw.1 ⟨n1.1.upw.eq_none e.1, n2.1.upw.eq_none e.2⟩),
        uniBoth_of (fun e => hw.1 ⟨n1.2.upw.eq_none e.1, n2.2.upw.eq_none e.2⟩)]
      exact ⟨⟨dep_both_iff.2 ⟨n1.1.dep, n2.1.dep⟩, up_both n1.1.upa n2.1.upa, up_pair_both n1.1.upw n2.1.upw⟩,
        ⟨dep_both_iff.2 ⟨n1.2.dep, n2.2.dep⟩, up_both n1.2.upa n2.2.upa, up_pair_both n1.2.upw n2.2.upw⟩⟩
    | both h' t' =>
      by_cases e : NeedOrd.both h t = NeedOrd.both h' t'
      · rw [← e, uni_same]
        exact ⟨⟨had, Up.refl _ _, Up.refl _ _⟩, ⟨had, Up.refl _ _, Up.refl _ _⟩⟩
      · obtain ⟨dp, dq⟩ := dep_both_iff.1 hwd
        simp only [NormO] at hw
        have n1 := ihh h' d' ha.1 hw.1 dh dp
        have n2 := iht t' d' ha.2 hw.2 dt dq
        rw [uni_both_both e, uni_both_both (fun x => e x.symm)]
        rw [uniBoth_of (fun x => e (by
            rw [n1.1.upa.eq_none x.1, n1.1.upw.eq_none x.1, n2.1.upa.eq_none x.2, n2.1.upw.eq_none x.2])),
          uniBoth_of (fun x => e (by
            rw [n1.2.upa.eq_none x.1, n1.2.upw.eq_none x.1, n2.2.upa.eq_none x.2, n2.2.upw.eq_none x.2]))]
        exact ⟨⟨dep_both_iff.2 ⟨n1.1.dep, n2.1.dep⟩, up_both n1.1.upa n2.1.upa, up_both n1.1.upw n2.1.upw⟩,
          ⟨dep_both_iff.2 ⟨n1.2.dep, n2.2.dep⟩, up_both n1.2.upa n2.2.upa, up_both n1.2.upw n2.2.upw⟩⟩
    | lax h' t' =>
      obtain ⟨dp, dq⟩ := dep_lax_iff.1 hwd
      rw [uni_both_lax, uni_lax_both]
      exact ⟨⟨had, Up.refl _ _, up_lax_both _ _ dp dq⟩, ⟨had, Up.refl _ _, up_lax_both _ _ dp dq⟩⟩
  | pair p q ihp ihq =>
    intro w d ha hw had hwd
    obtain ⟨d', rfl⟩ := dsucc (one_le_pair p q) had
    obtain ⟨dh, dt⟩ := dep_pair_iff.1 had
    simp only [NormO] at ha
    cases w with
    | none =>
      rw [uni_none_l, uni_none_r]
      exact ⟨⟨had, Up.refl _ _, up_none _ _⟩, ⟨had, Up.refl _ _, up_none _ _⟩⟩
    | this =>
      rw [uni_this_pair, uni_pair_this]
      have P : UniP (d' + 1) (NeedOrd.pair p q) NeedOrd.this (NeedOrd.both p q) :=
        ⟨dep_both_iff.2 ⟨dh, dt⟩, up_pair_both (Up.refl _ _) (Up.refl _ _), up_this_both _ _ _⟩
      exact ⟨P, P⟩
    | both h t =>
      obtain ⟨dp, dq⟩ := dep_both_iff.1 hwd
      simp only [NormO] at hw
      have n1 := ihp h d' ha.2.1 hw.1 dh dp
      have n2 := ihq t d' ha.2.2 hw.2 dt dq
      rw [uni_both_pair, uni_pair_both]
      rw [uniBoth_of (fun e => ha.1 ⟨n1.1.upa.eq_none e.1, n2.1.upa.eq_none e.2⟩),
        uniBoth_of (fun e => ha.1 ⟨n1.2.upa.eq_none e.1, n2.2.upa.eq_none e.2⟩)]
      exact ⟨⟨dep_both_iff.2 ⟨n1.1.dep, n2.1.dep⟩, up_pair_both n1.1.upa n2.1.upa, up_both n1.1.upw n2.1.upw⟩,
        ⟨dep_both_iff.2 ⟨n1.2.dep, n2.2.dep⟩, up_pair_both n1.2.upa n2.2.upa, up_both n1.2.upw n2.2.upw⟩⟩
    | pair p' q' =>
      by_cases e : NeedOrd.pair p q = NeedOrd.pair p' q'
      · rw [← e, uni_same]
        exact ⟨⟨had, Up.refl _ _, Up.refl _ _⟩, ⟨had, Up.refl _ _, Up.refl _ _⟩⟩
      · obtain ⟨dp, dq⟩ := dep_pair_iff.1 hwd
        simp only [NormO] at hw
        have n1 := ihp p' d' ha.2.1 hw.2.1 dh dp
        have n2 := ihq q' d' ha.2.2 hw.2.2 dt dq
        rw [uni_pair_pair e, uni_pair_pair (fun x => e x.symm)]
        rw [cons_pair_of (fun x => ha.1 ⟨n1.1.upa.eq_none x.1, n2.1.upa.eq_none x.2⟩),
          cons_pair_of (fun x => ha.1 ⟨n1.2.upa.eq_none x.1, n2.2.upa.eq_none x.2⟩)]
        exact ⟨⟨dep_pair_iff.2 ⟨n1.1.dep, n2.1.dep⟩, up_pair n1.1.upa n2.1.upa, up_pair n1.1.upw n2.1.upw⟩,
          ⟨dep_pair_iff.2 ⟨n1.2.dep, n2.2.dep⟩, up_pair n1.2.upa n2.2.upa, up_pair n1.2.upw n2.2.upw⟩⟩
    | lax h t =>
      obtain ⟨dp, dq⟩ := dep_lax_iff.1 hwd
      simp only [NormO] at hw
      have n1 := ihp h d' ha.2.1 hw.1 dh dp
      have n2 := ihq t d' ha.2.2 hw.2 dt dq
      rw [uni_pair_lax, uni_lax_pair]
      rw [cons_pair_of (fun x => ha.1 ⟨n1.2.upa.eq_none x.1, n2.2.upa.eq_none x.2⟩)]
      have P : UniP (d' + 1) (NeedOrd.pair p q) (NeedOrd.lax h t) (NeedOrd.pair (uniOrd h p) (uniOrd t q)) :=
        ⟨dep_pair_iff.2 ⟨n1.2.dep, n2.2.dep⟩, up_pair n1.2.upa n2.2.upa, up_lax_pair n1.2.upw n2.2.upw⟩
      exact ⟨P, P⟩
  | lax h t ihh iht =>
    intro w d ha hw had hwd
    obtain ⟨d', rfl⟩ := dsucc (one_le_lax h t) had
    obtain ⟨dh, dt⟩ := dep_lax_iff.1 had
    simp only [NormO] at ha
    cases w with
    | none =>
      rw [uni_none_l, uni_none_r]
      exact ⟨⟨had, Up.refl _ _, up_none _ _⟩, ⟨had, Up.refl _ _, up_none _ _⟩⟩
    | this =>
      rw [uni_this_lax, uni_lax_this]
      exact ⟨⟨dep_this _, up_lax_this dh dt, Up.refl _ _⟩, ⟨dep_this _, up_lax_this dh dt, Up.refl _ _⟩⟩
    | both h' t' =>
      rw [uni_both_lax, uni_lax_both]
      exact ⟨⟨hwd, up_lax_both _ _ dh dt, Up.refl _ _⟩, ⟨hwd, up_lax_both _ _ dh dt, Up.refl _ _⟩⟩
    | pair p q =>
      obtain ⟨dp, dq⟩ := dep_pair_iff.1 hwd
      simp only [NormO] at hw
      have n1 := ihh p d' ha.1 hw.2.1 dh dp
      have n2 := iht q d' ha.2 hw.2.2 dt dq
      rw [uni_pair_lax, uni_lax_pair]
      rw [cons_pair_of (fun x => hw.1 ⟨n1.1.upw.eq_none x.1, n2.1.upw.eq_none x.2⟩)]
      have P : UniP (d' + 1) (NeedOrd.lax h t) (NeedOrd.pair p q) (NeedOrd.pair (uniOrd h p) (uniOrd t q)) :=
        ⟨dep_pair_iff.2 ⟨n1.1.dep, n2.1.dep⟩, up_lax_pair n1.1.upa n2.1.upa, up_pair n1.1.upw n2.1.upw⟩
      exact ⟨P, P⟩
    | lax h' t' =>
      by_cases e : NeedOrd.lax h t = NeedOrd.lax h' t'
      · rw [← e, uni_same]
        exact ⟨⟨had, Up.refl _ _, Up.refl _ _⟩, ⟨had, Up.refl _ _, Up.refl _ _⟩⟩
      · obtain ⟨dp, dq⟩ := dep_lax_iff.1 hwd
        simp only [NormO] at hw
        have n1 := ihh h' d' ha.1 hw.1 dh dp
        have n2 := iht t' d' ha.2 hw.2 dt dq
        rw [uni_lax_lax e, uni_lax_lax (fun x => e x.symm)]
        exact ⟨⟨dep_lax_iff.2 ⟨n1.1.dep, n2.1.dep⟩, up_lax n1.1.upa n2.1.upa, up_lax n1.1.upw n2.1.upw⟩,
          ⟨dep_lax_iff.2 ⟨n1.2.dep, n2.2.dep⟩, up_lax n1.2.upa n2.2.upa, up_lax n1.2.upw n2.2.upw⟩⟩

/-! ## Normal form and depth through `+msg-need-ord` -/

/-- A shape that the loop keeps: in normal form, of depth at most `d`. -/
def DN (d : Nat) (x : NeedOrd) : Prop := NormO x ∧ ordDepth x ≤ d

theorem dn_none (d : Nat) : DN d NeedOrd.none := ⟨trivial, dep_none d⟩
theorem dn_this (d : Nat) : DN d NeedOrd.this := ⟨trivial, dep_this d⟩

theorem dn_uni {d : Nat} {a b : NeedOrd} (ha : DN d a) (hb : DN d b) : DN d (uniOrd a b) :=
  ⟨normO_uni ha.1 hb.1, (uni_rank a b d ha.1 hb.1 ha.2 hb.2).1.dep⟩

theorem dn_cons {d : Nat} {x y : NeedOrd} (hx : DN d x) (hy : DN d y) : DN (d + 1) (consOrd x y) := by
  unfold consOrd
  split
  · exact dn_none _
  · rename_i h; exact ⟨⟨h, hx.1, hy.1⟩, dep_pair_iff.2 ⟨hx.2, hy.2⟩⟩

theorem dn_both {d : Nat} {x y : NeedOrd} (hx : DN d x) (hy : DN d y) : DN (d + 1) (NeedOrd.both x y) :=
  ⟨⟨hx.1, hy.1⟩, dep_both_iff.2 ⟨hx.2, hy.2⟩⟩

theorem dn_lax {d : Nat} {x y : NeedOrd} (hx : DN d x) (hy : DN d y) : DN (d + 1) (NeedOrd.lax x y) :=
  ⟨⟨hx.1, hy.1⟩, dep_lax_iff.2 ⟨hx.2, hy.2⟩⟩

theorem dn_pair_parts {d : Nat} {p q : NeedOrd} (h : DN (d + 1) (NeedOrd.pair p q)) : DN d p ∧ DN d q :=
  ⟨⟨h.1.2.1, (dep_pair_iff.1 h.2).1⟩, ⟨h.1.2.2, (dep_pair_iff.1 h.2).2⟩⟩

theorem dn_both_parts {d : Nat} {p q : NeedOrd} (h : DN (d + 1) (NeedOrd.both p q)) : DN d p ∧ DN d q :=
  ⟨⟨h.1.1, (dep_both_iff.1 h.2).1⟩, ⟨h.1.2, (dep_both_iff.1 h.2).2⟩⟩

theorem dn_lax_parts {d : Nat} {p q : NeedOrd} (h : DN (d + 1) (NeedOrd.lax p q)) : DN d p ∧ DN d q :=
  ⟨⟨h.1.1, (dep_lax_iff.1 h.2).1⟩, ⟨h.1.2, (dep_lax_iff.1 h.2).2⟩⟩

theorem dn_capL {d : Nat} {x : NeedOrd} (less : Lore) (h : DN d x) : DN d (msgCapL less x) := by
  rcases msgCapL_cases less x with e | e
  · rw [e]; exact dn_this _
  · rw [e]; exact h

theorem dn_msgNone : ∀ (x : NeedOrd) (less : Lore) (d : Nat), DN d x → DN d (msgNone x less)
  | NeedOrd.none, _, d, _ => by simp only [msgNone]; exact dn_none d
  | NeedOrd.this, _, d, _ => by simp only [msgNone]; exact dn_this d
  | NeedOrd.lax h t, _, d, hx => by simp only [msgNone]; exact hx
  | NeedOrd.pair p q, less, d, hx => by
    cases hf : less.flat with
    | true => rw [msgNone_pair_flat p q hf]; exact dn_this d
    | false =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_pair p q) hx.2
      rw [msgNone_pair_split p q hf]
      exact dn_capL less
        (dn_cons (dn_msgNone p less.hed d' (dn_pair_parts hx).1) (dn_msgNone q less.tel d' (dn_pair_parts hx).2))
  | NeedOrd.both p q, less, d, hx => by
    cases hf : less.flat with
    | true => rw [msgNone_both_flat p q hf]; exact dn_this d
    | false =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_both p q) hx.2
      rw [msgNone_both_split p q hf]
      exact dn_capL less
        (dn_both (dn_msgNone p less.hed d' (dn_both_parts hx).1) (dn_msgNone q less.tel d' (dn_both_parts hx).2))

theorem dn_hed {d : Nat} {x : NeedOrd} (h : DN (d + 1) x) : DN d (ordHed x) := by
  cases x with
  | none => exact dn_none d
  | this => exact dn_none d
  | pair p q => exact (dn_pair_parts h).1
  | both p q => exact (dn_both_parts h).1
  | lax p q => exact (dn_lax_parts h).1

theorem dn_tel {d : Nat} {x : NeedOrd} (h : DN (d + 1) x) : DN d (ordTel x) := by
  cases x with
  | none => exact dn_none d
  | this => exact dn_none d
  | pair p q => exact (dn_pair_parts h).2
  | both p q => exact (dn_both_parts h).2
  | lax p q => exact (dn_lax_parts h).2

theorem dn_msgOne (s : NeedOrd) {dd : NeedOrd} (less : Lore) {d : Nat} (h : DN (d + 1) dd) :
    DN (d + 1) (msgOne s dd less) := by
  unfold msgOne
  split
  · exact dn_this _
  · dsimp only
    apply dn_capL
    repeat' split
    all_goals first
      | exact dn_both (dn_msgNone _ less.hed d (dn_hed h)) (dn_msgNone _ less.tel d (dn_tel h))
      | exact dn_cons (dn_msgNone _ less.hed d (dn_hed h)) (dn_msgNone _ less.tel d (dn_tel h))

/-- **`+msg-need-ord` keeps the normal form and does not deepen.** -/
theorem dn_msgOrd : ∀ (a b : NeedOrd) (less : Lore) (d : Nat), DN d a → DN d b → DN d (msgOrd a b less) := by
  intro a
  induction a with
  | none =>
    intro b less d ha hb
    cases b with
    | none => rw [msgOrd.eq_def, ite_eq_left rfl]; exact ha
    | this => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact hb
    | pair p q =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_pair p q) hb.2
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less hb
    | both p q =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_both p q) hb.2
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less hb
    | lax p q => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less d ha) hb
  | this =>
    intro b less d ha hb
    cases b with
    | none => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact ha
    | this => rw [msgOrd.eq_def, ite_eq_left rfl]; exact ha
    | pair p q =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_pair p q) hb.2
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less hb
    | both p q =>
      obtain ⟨d', rfl⟩ := dsucc (one_le_both p q) hb.2
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less hb
    | lax p q => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less d ha) hb
  | pair p q ihp ihq =>
    intro b less d ha hb
    obtain ⟨d', rfl⟩ := dsucc (one_le_pair p q) ha.2
    cases b with
    | none => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less ha
    | this => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less ha
    | pair p' q' =>
      by_cases e : NeedOrd.pair p q = NeedOrd.pair p' q'
      · rw [msgOrd.eq_def, ite_eq_left e]; exact ha
      · rw [msgOrd.eq_def, ite_eq_right e]
        exact dn_cons (ihp p' _ d' (dn_pair_parts ha).1 (dn_pair_parts hb).1)
          (ihq q' _ d' (dn_pair_parts ha).2 (dn_pair_parts hb).2)
    | both p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact dn_both (ihp p' _ d' (dn_pair_parts ha).1 (dn_both_parts hb).1)
        (ihq q' _ d' (dn_pair_parts ha).2 (dn_both_parts hb).2)
    | lax p' q' => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less _ ha) hb
  | both p q ihp ihq =>
    intro b less d ha hb
    obtain ⟨d', rfl⟩ := dsucc (one_le_both p q) ha.2
    cases b with
    | none => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less ha
    | this => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_msgOne _ less ha
    | pair p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact dn_both (ihp p' _ d' (dn_both_parts ha).1 (dn_pair_parts hb).1)
        (ihq q' _ d' (dn_both_parts ha).2 (dn_pair_parts hb).2)
    | both p' q' =>
      by_cases e : NeedOrd.both p q = NeedOrd.both p' q'
      · rw [msgOrd.eq_def, ite_eq_left e]; exact ha
      · rw [msgOrd.eq_def, ite_eq_right e]
        exact dn_both (ihp p' _ d' (dn_both_parts ha).1 (dn_both_parts hb).1)
          (ihq q' _ d' (dn_both_parts ha).2 (dn_both_parts hb).2)
    | lax p' q' => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less _ ha) hb
  | lax p q ihp ihq =>
    intro b less d ha hb
    obtain ⟨d', rfl⟩ := dsucc (one_le_lax p q) ha.2
    cases b with
    | none => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less _ hb) ha
    | this => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less _ hb) ha
    | pair p' q' => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less _ hb) ha
    | both p' q' => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact dn_uni (dn_msgNone _ less _ hb) ha
    | lax p' q' =>
      by_cases e : NeedOrd.lax p q = NeedOrd.lax p' q'
      · rw [msgOrd.eq_def, ite_eq_left e]; exact ha
      · rw [msgOrd.eq_def, ite_eq_right e]
        exact dn_lax (ihp p' _ d' (dn_lax_parts ha).1 (dn_lax_parts hb).1)
          (ihq q' _ d' (dn_lax_parts ha).2 (dn_lax_parts hb).2)

end Formalization.SkaModel.Total
