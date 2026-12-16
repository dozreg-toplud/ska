import lemmas.RunS.RunZero
import lemmas.RunS.RunLerfSoft

/-! # (RUN) for `[%1 k]` toward a need with entries at soft labels: M4 (track RN1, Opus 5.5, 2026-12-16)

`+mede` (Hoon line 5967) at an entry at a soft label (the gate, line 5975, and its loop, line 5991) puts the
immediates of the parts of the constant in front of the block of the bond of the call, and where the constant is
an atom and the need wants a cell, `+crash-need` (line 6086) puts `[%imm n r]` into a new `r` in front of the
HEAD of the call and records `[r ned at pre]` at the call (`+soft-ask`, line 5397).  Under the cut with a try per
cell (`softCut`) this is exact: the cut of the constant at the label is the cut of the recorded atoms with the
immediates.

1. Axes: `under`, `+peg` facts, `softRel_step`: the place that `+soft-ask` records at the axis `x` of the noun
   of an entry is the place that the cut reaches by going down the halves (`descend`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Axes -/

theorem mpeg_step (a : Nat) {b : Nat} (hb : 1 ≤ b) {i : Nat} (hi : i < 2) :
    Hoon.pegF a (2 * b + i) = 2 * Hoon.pegF a b + i := by
  rw [zpeg_eq a (2 * b + i)]
  by_cases h2 : 2 * b + i = 2
  · have : b = 1 ∧ i = 0 := by omega
    obtain ⟨rfl, rfl⟩ := this
    simp [zpeg_one]; omega
  by_cases h3 : 2 * b + i = 3
  · have : b = 1 ∧ i = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    simp [zpeg_one]; omega
  rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg (by omega)]
  have e1 : (2 * b + i) % 2 = i := by omega
  have e2 : (2 * b + i) / 2 = b := by omega
  rw [e1, e2]; omega

theorem mpeg_pos {a : Nat} (ha : 1 ≤ a) {b : Nat} (hb : 1 ≤ b) : 1 ≤ Hoon.pegF a b :=
  Nat.le_trans ha (zpeg_ge a b hb)

theorem mpeg_assoc (a : Nat) {b : Nat} (hb : 1 ≤ b) : ∀ c, 1 ≤ c →
    Hoon.pegF (Hoon.pegF a b) c = Hoon.pegF a (Hoon.pegF b c) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc
    by_cases c1 : c = 1
    · subst c1; rw [zpeg_one, zpeg_one]
    · have e : c = 2 * (c / 2) + c % 2 := by omega
      rw [e, mpeg_step _ (by omega) (by omega), mpeg_step _ (by omega) (by omega),
        ih (c / 2) (by omega) (by omega), mpeg_step _ (mpeg_pos hb (by omega)) (by omega)]

/-- `b` is a part of `a` (the axis `b` is the axis `r` of `a` for some `r`). -/
def under (a b : Nat) : Prop := ∃ r, 1 ≤ r ∧ b = Hoon.pegF a r

theorem under_refl (a : Nat) : under a a := ⟨1, Nat.le_refl _, (zpeg_one a).symm⟩

theorem under_le {a b : Nat} (h : under a b) : a ≤ b := by
  obtain ⟨r, hr, rfl⟩ := h; exact zpeg_ge a r hr

theorem under_iff {a : Nat} (ha : 1 ≤ a) (b : Nat) : under a b ↔ b = a ∨ (2 ≤ b ∧ under a (b / 2)) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    by_cases r1 : r = 1
    · subst r1; exact Or.inl (zpeg_one a)
    · right
      have e : r = 2 * (r / 2) + r % 2 := by omega
      have h1 : 1 ≤ Hoon.pegF a (r / 2) := mpeg_pos ha (by omega)
      rw [e, mpeg_step _ (by omega) (by omega)]
      refine ⟨by omega, r / 2, by omega, by omega⟩
  · rintro (rfl | ⟨h2, r, hr, e⟩)
    · exact under_refl _
    · refine ⟨2 * r + b % 2, by omega, ?_⟩
      rw [mpeg_step _ hr (by omega), ← e]; omega

theorem under_trans {a b c : Nat} (hb : under a b) (hc : under b c) : under a c := by
  obtain ⟨r, hr, rfl⟩ := hb
  obtain ⟨s, hs, rfl⟩ := hc
  exact ⟨Hoon.pegF r s, mpeg_pos hr hs, mpeg_assoc a hr s hs⟩

theorem under_child {x : Nat} (hx : 1 ≤ x) {i : Nat} (hi : i < 2) : under x (2 * x + i) :=
  ⟨2 + i, by omega, by rw [show 2 + i = 2 * 1 + i by omega, mpeg_step _ (Nat.le_refl _) hi, zpeg_one]⟩

/-- A part of a child is a part of the parent. -/
theorem under_of_child {x : Nat} (hx : 1 ≤ x) {i : Nat} (hi : i < 2) {z : Nat} (h : under (2 * x + i) z) :
    under x z := under_trans (under_child hx hi) h

/-- The parts of two children are apart. -/
theorem under_sib {x : Nat} (hx : 1 ≤ x) : ∀ z, ∀ {i j : Nat}, i < 2 → j < 2 → under (2 * x + i) z →
    under (2 * x + j) z → i = j := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro i j hi hj h1 h2
    rcases (under_iff (by omega) z).1 h1 with e1 | ⟨z2, u1⟩
    · rcases (under_iff (by omega) z).1 h2 with e2 | ⟨_, u2⟩
      · omega
      · have := under_le u2; omega
    · rcases (under_iff (by omega) z).1 h2 with e2 | ⟨_, u2⟩
      · have := under_le u1; omega
      · exact ih (z / 2) (by omega) hi hj u1 u2

theorem mpeg_inj {a : Nat} (ha : 1 ≤ a) : ∀ r, 1 ≤ r → ∀ r', 1 ≤ r' → Hoon.pegF a r = Hoon.pegF a r' → r = r' := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr r' hr' e
    by_cases r1 : r = 1
    · subst r1
      by_cases r1' : r' = 1
      · exact r1'.symm
      · rw [zpeg_one, show r' = 2 * (r' / 2) + r' % 2 by omega, mpeg_step _ (by omega) (by omega)] at e
        have := zpeg_ge a (r' / 2) (by omega); omega
    · by_cases r1' : r' = 1
      · subst r1'
        rw [zpeg_one, show r = 2 * (r / 2) + r % 2 by omega, mpeg_step _ (by omega) (by omega)] at e
        have := zpeg_ge a (r / 2) (by omega); omega
      · rw [show r = 2 * (r / 2) + r % 2 by omega, mpeg_step _ (by omega) (by omega),
          show r' = 2 * (r' / 2) + r' % 2 by omega, mpeg_step _ (by omega) (by omega)] at e
        have h := ih (r / 2) (by omega) (by omega) (r' / 2) (by omega) (by omega)
        omega

theorem under_div {a : Nat} (ha : 1 ≤ a) : ∀ b, under a b → ∃ k, b / 2 ^ k = a := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro h
    rcases (under_iff ha b).1 h with rfl | ⟨_, u⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨k, hk⟩ := ih (b / 2) (by have := under_le u; omega) u
      exact ⟨k + 1, by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; exact hk⟩

/-! Copied from `lemmas/Ska/CompIntoLook.lean` (its import chain holds the
unbuilt `lemmas.Ska.CompModel`). -/

theorem pegF_eq' (a b : Nat) :
    Hoon.pegF a b = if b = 1 then a else if b = 2 then a * 2 else if b = 3 then a * 2 + 1
      else if b < 1 then 0 else b % 2 + Hoon.pegF a (b / 2) * 2 := by
  rw [Hoon.pegF]

/-! ## `+gep` -/

theorem metF_two' (x : Nat) (h : 0 < x) : Hoon.metF 0 x = Hoon.metF 0 (x / 2) + 1 := by
  rw [Hoon.metF_pos 0 x h]

theorem metF_div_pow' : ∀ (k x : Nat), 1 ≤ x / 2 ^ k → Hoon.metF 0 x = Hoon.metF 0 (x / 2 ^ k) + k := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have e : x / 2 ^ (k + 1) = x / 2 / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [e] at hx ⊢
    have h2 : 1 ≤ x / 2 := by
      rcases Nat.eq_zero_or_pos (x / 2) with h | h
      · rw [h, Nat.zero_div] at hx; omega
      · exact h
    rw [metF_two' x (by omega), ih (x / 2) hx]
    omega

theorem pegF_pow' : ∀ (a d m : Nat), m < 2 ^ d → Hoon.pegF a (2 ^ d + m) = a * 2 ^ d + m := by
  intro a d
  induction d with
  | zero => intro m hm; simp at hm; subst hm; rw [pegF_eq']; simp
  | succ d ih =>
    intro m hm
    have p2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have pp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pegF_eq']
    by_cases h2 : 2 ^ (d + 1) + m = 2
    · have d0 : d = 0 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact h
        · have : 2 ≤ 2 ^ d := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; simpa using this
          omega
      subst d0
      have : m = 0 := by simp at h2; omega
      subst this; simp
    by_cases h3 : 2 ^ (d + 1) + m = 3
    · have d0 : d = 0 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact h
        · have : 2 ≤ 2 ^ d := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; simpa using this
          omega
      subst d0
      have : m = 1 := by simp at h3; omega
      subst this; simp
    rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg (by omega)]
    have e1 : (2 ^ (d + 1) + m) / 2 = 2 ^ d + m / 2 := by omega
    have e2 : (2 ^ (d + 1) + m) % 2 = m % 2 := by omega
    rw [e1, e2, ih (m / 2) (by omega), p2]
    have : a * (2 * 2 ^ d) = a * 2 ^ d * 2 := by rw [Nat.mul_comm 2, Nat.mul_assoc]
    rw [this]
    omega

theorem gep_crash' {a b : Nat} : gep a b = Option.none ↔ a = 0 ∨ b = 0 := by
  unfold gep
  by_cases a0 : a = 0
  · simp [a0]
  by_cases b0 : b = 0
  · simp [b0]
  simp only [a0, b0, if_false, or_self, iff_false]
  split
  · simp
  split
  · simp
  split <;> simp

/-- An answer `[~ r]` of `+gep`: `b` is the axis `r` of the axis `a`. -/
theorem gep_some' {a b r : Nat} (h : gep a b = some (some r)) :
    1 ≤ a ∧ 1 ≤ r ∧ b = Hoon.pegF a r ∧ (r = 1 → b = a) := by
  unfold gep at h
  by_cases a0 : a = 0
  · simp [a0] at h
  by_cases b0 : b = 0
  · simp [b0] at h
  simp only [a0, b0, if_false] at h
  by_cases ab : a = b
  · simp only [ab, if_true, Option.some.injEq] at h
    subst h; subst ab
    refine ⟨by omega, Nat.le_refl _, ?_, fun _ => rfl⟩
    rw [pegF_eq']; simp
  rw [if_neg ab] at h
  by_cases ba : b < a
  · simp [ba] at h
  rw [if_neg ba] at h
  generalize hd : Hoon.metF 0 b - Hoon.metF 0 a = d at h
  by_cases ht : b / 2 ^ d ≠ a
  · simp [ht] at h
  simp only [ht, if_false, Option.some.injEq] at h
  simp only [ne_eq, Decidable.not_not] at ht
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm] at h
  have hm : b % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have e := Nat.two_pow_add_eq_or_of_lt hm 1
  rw [Nat.mul_one] at e
  rw [← e] at h
  subst h
  refine ⟨by omega, by have := Nat.two_pow_pos d; omega, ?_, fun h1 => ?_⟩
  · rw [pegF_pow' a d _ hm, ← ht, Nat.mul_comm]
    exact (Nat.div_add_mod b (2 ^ d)).symm
  · have : 2 ^ d = 1 := by omega
    have d0 : d = 0 := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact h
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; simp at this; omega
    subst d0; simp at ht; exact ht

/-- An answer `~` of `+gep`: `b` is not under `a`. -/
theorem gep_none' {a b : Nat} (h : gep a b = some Option.none) : ∀ k, b / 2 ^ k ≠ a := by
  unfold gep at h
  by_cases a0 : a = 0
  · simp [a0] at h
  by_cases b0 : b = 0
  · simp [b0] at h
  simp only [a0, b0, if_false] at h
  by_cases ab : a = b
  · simp [ab] at h
  rw [if_neg ab] at h
  intro k hk
  by_cases ba : b < a
  · have : b / 2 ^ k ≤ b := Nat.div_le_self _ _
    omega
  rw [if_neg ba] at h
  have hm := metF_div_pow' k b (by omega)
  rw [hk] at hm
  have hd : Hoon.metF 0 b - Hoon.metF 0 a = k := by omega
  rw [hd, hk] at h
  simp at h

theorem cap_four' {a : Nat} (h : 4 ≤ a) : cap a = cap (a / 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [cap]

theorem cap_23' (a : Nat) (h : 2 ≤ a) : cap a = 2 ∨ cap a = 3 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | h4
    · simp [cap]
    · simp [cap]
    · rw [cap_four' h4]; exact ih (a / 2) (by omega) (by omega)

/-- `+gep` of a part. -/
theorem gep_under {a b r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (e : b = Hoon.pegF a r) : gep a b = some (some r) := by
  have hb : 1 ≤ b := by rw [e]; exact mpeg_pos ha hr
  cases hg : gep a b with
  | none => rcases gep_crash'.1 hg with h | h <;> omega
  | some o =>
    cases o with
    | none =>
      obtain ⟨k, hk⟩ := under_div ha b ⟨r, hr, e⟩
      exact absurd hk (gep_none' hg k)
    | some r' =>
      obtain ⟨_, hr', e', _⟩ := gep_some' hg
      rw [mpeg_inj ha r hr r' hr' (e.symm.trans e')]

/-- `+gep` of an axis that is no part. -/
theorem gep_not_under {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ¬ under a b) : gep a b = some Option.none := by
  cases hg : gep a b with
  | none => rcases gep_crash'.1 hg with h | h <;> omega
  | some o =>
    cases o with
    | none => rfl
    | some r' =>
      obtain ⟨_, hr', e', _⟩ := gep_some' hg
      exact absurd ⟨r', hr', e'⟩ h

/-- The two halves of a place: what `softCut` goes down to at a cell. -/
def descend (np : Nat × Nat) (i : Nat) : Nat × Nat :=
  if i = 0 then ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1
  else ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2

theorem softHalves_one' {node : Nat} (h : node ≠ 0) :
    softHalves node 1 = some ((Hoon.pegF node 2, 1), (Hoon.pegF node 3, 1)) := by
  unfold softHalves; rw [if_neg h, if_pos rfl]

theorem descend_one {node : Nat} (h : node ≠ 0) {i : Nat} (hi : i < 2) :
    descend (node, 1) i = (Hoon.pegF node (2 + i), 1) := by
  unfold descend
  simp only [softHalves_one' h, Option.getD_some]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

theorem descend_zero (p i : Nat) : descend (0, p) i = (0, 1) := by
  unfold descend softHalves; split <;> simp

/-- **The place that `+soft-ask` records at a half** is the half of the place at the axis: `+soft-rel` at
`(peg x 2)` and `(peg x 3)` goes down the halves as the cut does. -/
theorem softRel_step {node pre x : Nat} (hn : node ≠ 0) (hp : 1 ≤ pre) (hx : 1 ≤ x) {i : Nat} (hi : i < 2)
    {np : Nat × Nat} (h : softRel node pre x = some np) : softRel node pre (2 * x + i) = some (descend np i) := by
  unfold softRel at h ⊢
  rw [if_neg hn] at h ⊢
  have hxi : 1 ≤ 2 * x + i := by omega
  by_cases ux : under x pre
  · obtain ⟨d, hd, e⟩ := ux
    rw [gep_under hx hd e] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    by_cases d1 : d = 1
    · subst d1
      rw [zpeg_one] at e; subst e
      rw [gep_not_under hxi hp (fun u => by have := under_le u; omega)]
      simp only [Option.bind_some]
      rw [gep_under hp (show 1 ≤ 2 + i by omega)
        (by rw [show 2 + i = 2 * 1 + i by omega, mpeg_step _ (Nat.le_refl _) hi, zpeg_one]),
        descend_one hn hi]
      rfl
    · -- the place is below a half
      have hd2 : 2 ≤ d := by omega
      have hdc : d = Hoon.pegF (cap d) (mas d) := by
        clear e
        induction d using Nat.strongRecOn with
        | ind d ih =>
          by_cases d4 : 4 ≤ d
          · rw [cap_four d d4, mas_four d d4]
            have h2 : 2 ≤ d / 2 := by omega
            have := ih (d / 2) (by omega) (by omega) (by omega) h2
            rw [show d % 2 + mas (d / 2) * 2 = 2 * mas (d / 2) + d % 2 by omega,
              mpeg_step _ (mas_pos _ h2) (by omega), ← this]
            omega
          · rcases (by omega : d = 2 ∨ d = 3) with rfl | rfl <;> simp [cap, mas, zpeg_one]
      have hc := cap_23' d hd2
      have hm := mas_pos d hd2
      have ec : Hoon.pegF x (cap d) = 2 * x + (cap d - 2) := by
        rw [show cap d = 2 * 1 + (cap d - 2) by omega, mpeg_step _ (Nat.le_refl _) (by omega), zpeg_one]; omega
      have epre : pre = Hoon.pegF (2 * x + (cap d - 2)) (mas d) := by
        rw [e, ← ec, mpeg_assoc x (by omega) (mas d) hm, ← hdc]
      have hsh : softHalves node d = if cap d = 2 then some ((node, mas d), (0, 1)) else some ((0, 1), (node, mas d)) := by
        unfold softHalves; rw [if_neg hn, if_neg (by omega), if_neg (by omega)]
      by_cases hci : cap d - 2 = i
      · rw [hci] at epre
        rw [gep_under hxi hm epre]
        simp only [Option.bind_some]
        unfold descend; rw [hsh]
        rcases hc with hc | hc <;> rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> (clear hdc; simp only [hc] at hci ⊢) <;> first | omega | exact absurd trivial hci | simp
      · have nu : ¬ under (2 * x + i) pre := fun u =>
          hci (under_sib hx pre (by omega) hi ⟨mas d, hm, epre⟩ u)
        rw [gep_not_under hxi hp nu]
        simp only [Option.bind_some]
        have nu2 : ¬ under pre (2 * x + i) := fun u =>
          hci (under_sib hx (2 * x + i) (by omega) hi (under_trans ⟨mas d, hm, epre⟩ u) (under_refl _))
        rw [gep_not_under hp hxi nu2]
        unfold descend; rw [hsh]
        rcases hc with hc | hc <;> rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> (clear hdc; simp only [hc] at hci ⊢) <;> first | omega | exact absurd trivial hci | simp
  · rw [gep_not_under hx hp ux] at h
    simp only [Option.bind_some] at h
    have nu : ¬ under (2 * x + i) pre := fun u => ux (under_of_child hx hi u)
    rw [gep_not_under hxi hp nu]
    simp only [Option.bind_some]
    by_cases up : under pre x
    · obtain ⟨z, hz, e⟩ := up
      rw [gep_under hp hz e] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have e2 : 2 * x + i = Hoon.pegF pre (Hoon.pegF z (2 + i)) := by
        rw [← mpeg_assoc pre hz (2 + i) (by omega), ← e, show 2 + i = 2 * 1 + i by omega,
          mpeg_step _ (Nat.le_refl _) hi, zpeg_one]
      rw [gep_under hp (mpeg_pos hz (by omega)) e2]
      simp only [Option.map_some]
      have hnz : Hoon.pegF node z ≠ 0 := by have := mpeg_pos (show 1 ≤ node by omega) hz; omega
      rw [descend_one hnz hi, mpeg_assoc node hz (2 + i) (by omega)]
    · rw [gep_not_under hp hx up] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have nu2 : ¬ under pre (2 * x + i) := fun u => by
        rcases (under_iff hp _).1 u with e | ⟨_, u2⟩
        · exact ux ⟨2 + i, by omega, by
            rw [← e, show 2 + i = 2 * 1 + i by omega, mpeg_step _ (Nat.le_refl _) hi, zpeg_one]⟩
        · exact up (by rw [show (2 * x + i) / 2 = x by omega] at u2; exact u2)
      rw [gep_not_under hp hxi nu2, descend_zero]
      rfl

end Formalization.SkaModel.RunSpec
