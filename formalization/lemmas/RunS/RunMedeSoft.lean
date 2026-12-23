import lemmas.RunS.RunZero
import lemmas.RunS.RunLerfSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for `[%1 k]` toward a need with entries at soft labels: M4 (track RN1, Opus 5.5, 2026-12-16)

`+mede` (Hoon line 5967) at an entry at a soft label (the gate, line 5975, and its loop, line 5991) puts the
immediates of the parts of the constant in front of the block of the bond of the call, and where the constant is
an atom and the need wants a cell, `+crash-need` (line 6086) puts `[%imm n r]` into a new `r` in front of the
HEAD of the call and records `[r ned at pre]` at the call (`+soft-ask`, line 5397).  Under the cut with a try per
cell (`softCut`) this is exact: the cut of the constant at the label is the cut of the recorded atoms with the
immediates.

1. Axes: `under`, `+peg` facts, `softRel_step`: the place that `+soft-ask` records at the axis `x` of the noun
   of an entry is the place that the cut reaches by going down the halves (`descend`).
2. `wr`, `immOps`, `CutRel`: two cuts up to immediates (same tries, the same nouns in the registers of the
   callee's need once the immediates have run, no immediate into a register of a try).  `CutRel.comb`: a cell.
3. `crashNeedS_soft`, `LoopS`, `medeLoop_soft`: **the loop of the gate at a soft label, exact per cell**: the
   cut of the constant at the place of the axis is the cut of the recorded atoms up to the immediates.
4. `GateS`, `medeGate_soft`: the gate at a soft label, against the request at the label (`takePend`).
5. `fill_rec`, `softX_respKR`: the hooks at the block of a bond, one side with the requests at its labels, the
   other with records and immediates (`Hook.RespK`).
6. `runSoft_heads`: the run with ops in front of the heads of soft calls, against the run without them, when
   the block of a bond is entered from its head only.
7. `SoftDom.predU`: the clause `pred` of (DOM) over the open code.  (DOM) itself, `SoftDom`, is in `RunHop.lean`,
   a field of `StOK` since the fold (Fable 5.2, 2026-12-16).

The walk over all entries of the need is in `RunMedeWalk.lean`, the law (M4) in `RunMedeLaw.lean`.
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


/-! ## 2. Immediates, and the relation of two cuts up to them -/

/-- Writing the registers of a list, in order. -/
def wr (K : List (Nat × Noun)) (m : Regs) : Regs := K.foldl (fun m x => HoonMap.put m x.1 (some x.2)) m

/-- The ops `[%imm n r]` of a list of registers and nouns. -/
def immOps (K : List (Nat × Noun)) : List Pole := K.map fun x => Pole.imm x.2 x.1

theorem lopS_immOps : ∀ (K : List (Nat × Noun)) (m : Regs), lopS (immOps K) m = some (wr K m)
  | [], _ => rfl
  | x :: K, m => by
    show lopS (immOps K) (HoonMap.put m x.1 (some x.2)) = _
    rw [lopS_immOps K]; rfl

theorem immOps_append (a b : List (Nat × Noun)) : immOps (a ++ b) = immOps a ++ immOps b := List.map_append

theorem wr_append (a b : List (Nat × Noun)) (m : Regs) : wr (a ++ b) m = wr b (wr a m) := by
  unfold wr; rw [List.foldl_append]

theorem wr_loc : ∀ (K : List (Nat × Noun)), Loc (fun x => ∃ y ∈ K, y.1 = x) (wr K)
  | [] => ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | y :: K => by
    have ih := wr_loc K
    constructor
    · intro m x hx
      show HoonMap.get (wr K (HoonMap.put m y.1 (some y.2))) x = _
      rw [ih.out _ x (fun ⟨z, hz, e⟩ => hx ⟨z, List.mem_cons_of_mem _ hz, e⟩), HoonMap.get_put,
        if_neg (fun e => hx ⟨y, List.mem_cons_self .., e.symm⟩)]
    · intro m m' x h
      show HoonMap.get (wr K (HoonMap.put m y.1 (some y.2))) x = HoonMap.get (wr K (HoonMap.put m' y.1 (some y.2))) x
      refine ih.loc _ _ x ?_
      rw [HoonMap.get_put, HoonMap.get_put]
      split
      · rfl
      · exact h

/-- **Two cuts, up to immediates `KB`**: both crash, or they have the same tries, and on the registers of the
callee's need the first one's nouns are those of the second one with the immediates after them, and no
immediate is into a register of a try. -/
def CutRel (cal : List Nat) (KB : List (Nat × Noun)) : Option Cut → Option Cut → Prop
  | Option.none, Option.none => True
  | some cG, some cR => cR.tries = cG.tries ∧
      (∀ m y, y ∈ cal → HoonMap.get (wr KB (fillOwnC cal cR.own m)) y = HoonMap.get (fillOwnC cal cG.own m) y) ∧
      ∀ t ∈ cG.tries, ∀ r ∈ flattenNeed t.2.2, ∀ q ∈ KB, q.1 ≠ r
  | _, _ => False

theorem CutRel.nil_some (cal : List Nat) (c : Cut) :
    CutRel cal [] (some c) (some ⟨c.own ++ [], c.tries ++ []⟩) :=
  ⟨by simp, fun m y _ => by simp [wr], fun _ _ _ _ q hq => by cases hq⟩

theorem CutRel.nil (cal : List Nat) (x : Option Cut) :
    CutRel cal [] x (x.map fun c => ⟨c.own ++ [], c.tries ++ []⟩) := by
  cases x with
  | none => trivial
  | some c => exact CutRel.nil_some cal c

/-- **Two halves, the noun of a part before them**: the relation of the cut of a cell from those of its
halves, whose registers are apart. -/
theorem CutRel.comb {cal : List Nat} {KB1 KB2 pre : List (Nat × Noun)} {X1 X2 Y1 Y2 : Option Cut}
    {D1 D2 Dp : Nat → Prop} (h1 : CutRel cal KB1 X1 Y1) (h2 : CutRel cal KB2 X2 Y2)
    (hd12 : ∀ y, D1 y → ¬ D2 y) (hdp1 : ∀ y, Dp y → ¬ D1 y) (hdp2 : ∀ y, Dp y → ¬ D2 y)
    (hk1 : ∀ q ∈ KB1, D1 q.1) (hk2 : ∀ q ∈ KB2, D2 q.1) (hkp : ∀ q ∈ pre, Dp q.1)
    (hx1 : ∀ c, X1 = some c → ∀ q ∈ c.own, D1 q.1) (hx2 : ∀ c, X2 = some c → ∀ q ∈ c.own, D2 q.1)
    (hy1 : ∀ c, Y1 = some c → ∀ q ∈ c.own, D1 q.1) (hy2 : ∀ c, Y2 = some c → ∀ q ∈ c.own, D2 q.1)
    (ht1 : ∀ c, X1 = some c → ∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, D1 r)
    (ht2 : ∀ c, X2 = some c → ∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, D2 r)
    (hpre : ∀ m m' y, y ∈ cal → Dp y → HoonMap.get (wr pre m) y = HoonMap.get (fillOwnC cal pre m') y) :
    CutRel cal (KB2 ++ KB1 ++ pre)
      (X1.bind fun x => X2.map fun y => ⟨pre ++ (x.own ++ y.own), x.tries ++ y.tries⟩)
      (Y1.bind fun x => Y2.map fun y => ⟨x.own ++ y.own, x.tries ++ y.tries⟩) := by
  cases X1 with
  | none =>
    cases Y1 with
    | none => trivial
    | some _ => exact h1.elim
  | some x1 =>
    cases Y1 with
    | none => exact h1.elim
    | some y1 =>
      cases X2 with
      | none =>
        cases Y2 with
        | none => trivial
        | some _ => exact h2.elim
      | some x2 =>
        cases Y2 with
        | none => exact h2.elim
        | some y2 =>
          obtain ⟨t1, o1, k1⟩ := h1
          obtain ⟨t2, o2, k2⟩ := h2
          refine ⟨by simp only; rw [t1, t2], fun m y hy => ?_, fun t ht r hr q hq e => ?_⟩
          rotate_left
          · simp only at ht
            rcases List.mem_append.1 ht with ht | ht
            · have d1 := ht1 x1 rfl t ht r hr
              rcases List.mem_append.1 hq with hq | hq
              · rcases List.mem_append.1 hq with hq | hq
                · exact hd12 r d1 (by rw [← e]; exact hk2 q hq)
                · exact k1 t ht r hr q hq e
              · exact hdp1 r (by rw [← e]; exact hkp q hq) d1
            · have d2 := ht2 x2 rfl t ht r hr
              rcases List.mem_append.1 hq with hq | hq
              · rcases List.mem_append.1 hq with hq | hq
                · exact k2 t ht r hr q hq e
                · exact hd12 r (by rw [← e]; exact hk1 q hq) d2
              · exact hdp2 r (by rw [← e]; exact hkp q hq) d2
          simp only
          have lK1 := (wr_loc KB1).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hk1 q hq)
          have lK2 := (wr_loc KB2).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hk2 q hq)
          have lKp := (wr_loc pre).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hkp q hq)
          have lX1 := (fillOwnC_loc cal x1.own).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hx1 x1 rfl q hq)
          have lX2 := (fillOwnC_loc cal x2.own).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hx2 x2 rfl q hq)
          have lY1 := (fillOwnC_loc cal y1.own).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hy1 y1 rfl q hq)
          have lY2 := (fillOwnC_loc cal y2.own).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hy2 y2 rfl q hq)
          have lP := (fillOwnC_loc cal pre).mono (fun z ⟨q, hq, e⟩ => by rw [← e]; exact hkp q hq)
          rw [wr_append, wr_append, fillOwnC_append, fillOwnC_append, fillOwnC_append]
          by_cases yp : Dp y
          · rw [hpre _ (fillOwnC cal x2.own (fillOwnC cal x1.own m)) y hy yp]
            -- the part is written last on the first side; on the second side nothing after it writes `y`
            have e1 : HoonMap.get (fillOwnC cal x2.own (fillOwnC cal x1.own (fillOwnC cal pre m))) y =
                HoonMap.get (fillOwnC cal pre m) y := by
              rw [lX2.out _ y (hdp2 y yp), lX1.out _ y (hdp1 y yp)]
            rw [e1]
            exact lP.loc _ _ y (by rw [lX2.out _ y (hdp2 y yp), lX1.out _ y (hdp1 y yp)])
          · rw [lKp.out _ y yp]
            by_cases y1' : D1 y
            · have n2 : ¬ D2 y := hd12 y y1'
              rw [lK1.loc _ (fillOwnC cal y1.own m) y (by rw [lK2.out _ y n2, lY2.out _ y n2]), o1 m y hy,
                lX2.out _ y n2]
              exact lX1.loc _ _ y (lP.out m y yp).symm
            · rw [lK1.out _ y y1']
              by_cases y2' : D2 y
              · rw [o2 _ y hy]
                refine lX2.loc _ _ y ?_
                rw [lY1.out _ y y1', lX1.out _ y y1', lP.out _ y yp]
              · rw [lK2.out _ y y2', lY2.out _ y y2', lY1.out _ y y1', lX2.out _ y y2', lX1.out _ y y1',
                  lP.out _ y yp]

/-! ## 3. The loop of the gate of `+mede` at a soft label -/

theorem Prep.congr {K K' : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g') (e : ∀ y, K y = K' y) :
    Prep K' g g' := by
  have : K = K' := funext e
  subst this; exact h

/-- `+soft-rel` at a soft part whose node is not 0 and whose prefix is 0 crashes. -/
theorem softRel_pre0 {node x : Nat} (hn : node ≠ 0) : softRel node 0 x = Option.none := by
  unfold softRel
  rw [if_neg hn, (gep_crash' (a := x) (b := 0)).2 (Or.inr rfl)]
  rfl

theorem addOps_re {o : Nat} {ops : List Pole} {g g' : Gen TM} {u : Unit} (h : addOps o ops g = some (u, g')) :
    g'.re = g.re := by
  unfold addOps at h
  split at h
  · cases h; rfl
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; cases h; rfl

/-- **`+crash-need` at a soft label, for an atom**: `[%imm n r]` into a new `r` in front of the head of the call,
and the record `[r ned at pre]` at the call, at the place of the axis `x`. -/
theorem crashNeedS_soft {o n x : Nat} {ned : Need} {s s' : GenSf TM} {sp : SoftPart} {c : SoftCall}
    (h : crashNeedS o (Sum.inl n) ned x s = some ((), s')) (hd : s.g.drop = false)
    (hp : HoonMap.get s.sofp o = some sp) (hc : HoonMap.get s.soft sp.o = some c) :
    ∃ nd pr, softRel sp.node sp.pre x = some (nd, pr) ∧
      Prep (fun y => if y = c.head then [Pole.imm (A n) s.g.re] else []) s.g s'.g ∧ s'.g.re = s.g.re + 1 ∧
      s'.sofp = s.sofp ∧
      s'.soft = HoonMap.put s.soft sp.o { c with req := (s.g.re, ned, nd, pr) :: c.req } := by
  unfold crashNeedS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s1) := h0
  rw [hp] at h0'
  cases h0'
  obtain ⟨r, s2, h1, h⟩ := bind_some h
  obtain ⟨g2, h1', rfl⟩ := liftS_some h1
  have h1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r, g2) := h1'
  cases h1''
  obtain ⟨hh, s3, h2, h⟩ := bind_some h
  have h2' : (HoonMap.get s.soft sp.o).map (fun c => (c.head, (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ :
      GenSf TM))) = some (hh, s3) := h2
  rw [hc] at h2'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
  obtain ⟨rfl, rfl⟩ := h2'
  obtain ⟨u, s4, h3, h⟩ := bind_some h
  obtain ⟨g4, h3', rfl⟩ := liftS_some h3
  have hp4 := prep_addOps ({ s.g with re := s.g.re + 1 } : Gen TM) g4 _ _ hd h3'
  have hd4 : g4.drop = false := by have := congrArg Gen.drop hp4.rest; rw [this]; exact hd
  obtain ⟨p', nd, pr, c', hp', hrel, hc', rfl⟩ := softAsk_some h hd4
  simp only at hp' hc'
  rw [hp] at hp'
  cases hp'
  rw [hc] at hc'
  cases hc'
  refine ⟨nd, pr, hrel, ?_, ?_, rfl, rfl⟩
  · exact ((Prep.re s.g _ (Nat.le_succ _)).trans hp4).congr (fun y => by simp)
  · exact addOps_re h3'

/-! ### The nodes of the halves (since 2026-12-21, run 33, for the fact (N) of the records of the loop) -/

theorem peg_child (x : Nat) {i : Nat} (hi : i < 2) : Hoon.pegF x (2 + i) = 2 * x + i := by
  rw [show 2 + i = 2 * 1 + i by omega, mpeg_step _ (Nat.le_refl _) hi, zpeg_one]

/-- The nodes of the halves of a place: one of them is 0, or they are the two children of the node. -/
theorem descend_nodes (nd pr : Nat) :
    ((descend (nd, pr) 0).1 = 0 ∨ (descend (nd, pr) 1).1 = 0) ∨
      (nd ≠ 0 ∧ (descend (nd, pr) 0).1 = 2 * nd ∧ (descend (nd, pr) 1).1 = 2 * nd + 1) := by
  unfold descend softHalves
  by_cases hn : nd = 0
  · simp [hn]
  · by_cases h1 : pr = 1
    · refine Or.inr ⟨hn, ?_, ?_⟩
      · simpa [hn, h1] using peg_child nd (i := 0) (by omega)
      · simpa [hn, h1] using peg_child nd (i := 1) (by omega)
    · by_cases h0 : pr = 0
      · simp [hn, h0]
      · by_cases hc : cap pr = 2 <;> simp [hn, h1, h0, hc]

/-- The node of a half of a place is 0, the node itself, or a child of the node. -/
theorem descend_node (nd pr i : Nat) :
    (descend (nd, pr) i).1 = 0 ∨ (descend (nd, pr) i).1 = nd ∨
      (nd ≠ 0 ∧ ∃ j, j < 2 ∧ (descend (nd, pr) i).1 = 2 * nd + j) := by
  unfold descend softHalves
  by_cases hn : nd = 0
  · by_cases hi : i = 0 <;> simp [hn, hi]
  · by_cases h1 : pr = 1
    · refine Or.inr (Or.inr ⟨hn, ?_⟩)
      by_cases hi : i = 0
      · exact ⟨0, by omega, by simpa [hn, h1, hi] using peg_child nd (i := 0) (by omega)⟩
      · exact ⟨1, by omega, by simpa [hn, h1, hi] using peg_child nd (i := 1) (by omega)⟩
    · by_cases h0 : pr = 0
      · by_cases hi : i = 0 <;> simp [hn, h0, hi]
      · by_cases hc : cap pr = 2 <;> by_cases hi : i = 0 <;> simp [hn, h1, h0, hc, hi]

/-- A node apart from a node is apart from its children. -/
theorem napart_child {nd m j : Nat} (hn : nd ≠ 0) (hj : j < 2) (h : NApart nd m) : NApart (2 * nd + j) m := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact absurd h hn
  · exact Or.inr (Or.inl h)
  · by_cases m0 : m = 0
    · exact Or.inr (Or.inl m0)
    · refine Or.inr (Or.inr ⟨fun hc => h1 (under_of_child (by omega) hj hc), fun hc => ?_⟩)
      rcases (under_iff (by omega) (2 * nd + j)).1 hc with e | ⟨_, u⟩
      · exact h1 (by rw [← e]; exact under_child (by omega) hj)
      · rw [show (2 * nd + j) / 2 = nd by omega] at u
        exact h2 u

/-- A predicate of a need at a place that the halves of a cell keep, at the places that the cut goes down to
(`descend`): what the places of the records of the loop of `+mede` are stated with (since 2026-12-21, run 33,
for (REQ-SHAPE); the predicate in use is (ENT-SHAPE) with "no `%lax`", `halvesClosed_shape`). -/
def HalvesClosed (Sh : Nat → Need → Nat → Prop) : Prop :=
  ∀ nd pr h t e, (e = Need.pair h t ∨ ∃ r, e = Need.both r h t) → Sh nd e pr →
    Sh (descend (nd, pr) 0).1 h (descend (nd, pr) 0).2 ∧ Sh (descend (nd, pr) 1).1 t (descend (nd, pr) 1).2

/-- "The node is 0 or the prefix is not 0" is kept by the halves. -/
theorem halvesClosed_pre : HalvesClosed (fun nd _ pr => nd = 0 ∨ pr ≠ 0) := by
  intro nd pr h t e _ hs
  have key : ∀ i, (descend (nd, pr) i).1 = 0 ∨ (descend (nd, pr) i).2 ≠ 0 := fun i => by
    by_cases hn : nd = 0
    · subst hn; rw [descend_zero]; exact Or.inl rfl
    · have h0 : pr ≠ 0 := by rcases hs with h' | h'; exact absurd h' hn; exact h'
      unfold descend softHalves
      by_cases h1 : pr = 1
      · by_cases hi : i = 0 <;> simp [hn, h1, hi]
      · have := mas_pos pr (by omega)
        by_cases hc : cap pr = 2 <;> by_cases hi : i = 0 <;> simp [hn, h1, h0, hc, hi] <;> omega
  exact ⟨key 0, key 1⟩

/-- "The node is apart from `m`" is kept by the halves. -/
theorem halvesClosed_apart (m : Nat) : HalvesClosed (fun nd _ _ => NApart nd m) := by
  intro nd pr h t e _ hs
  have key : ∀ i, NApart (descend (nd, pr) i).1 m := fun i => by
    rcases descend_node nd pr i with e0 | e0 | ⟨hn, j, hj, e0⟩
    · exact Or.inl e0
    · rw [e0]; exact hs
    · rw [e0]; exact napart_child hn hj hs
  exact ⟨key 0, key 1⟩

/-- "The node is 0 or a part of `d`" is kept by the halves. -/
theorem halvesClosed_under (d : Nat) : HalvesClosed (fun nd _ _ => nd = 0 ∨ (d ≠ 0 ∧ under d nd)) := by
  intro nd pr h t e _ hs
  have key : ∀ i, (descend (nd, pr) i).1 = 0 ∨ (d ≠ 0 ∧ under d (descend (nd, pr) i).1) := fun i => by
    rcases descend_node nd pr i with e0 | e0 | ⟨hn, j, hj, e0⟩
    · exact Or.inl e0
    · rw [e0]; exact hs
    · rcases hs with h0 | ⟨hd, hu⟩
      · exact absurd h0 hn
      · rw [e0]; exact Or.inr ⟨hd, under_trans hu (under_child (by omega) hj)⟩
  exact ⟨key 0, key 1⟩

/-- **The nodes under the two halves of a place are apart.** -/
theorem halves_cross {nd pr a b : Nat}
    (ha : a = 0 ∨ ((descend (nd, pr) 0).1 ≠ 0 ∧ under (descend (nd, pr) 0).1 a))
    (hb : b = 0 ∨ ((descend (nd, pr) 1).1 ≠ 0 ∧ under (descend (nd, pr) 1).1 b)) : NApart b a := by
  rcases ha with ha | ⟨ha0, hau⟩
  · exact Or.inr (Or.inl ha)
  rcases hb with hb | ⟨hb0, hbu⟩
  · exact Or.inl hb
  rcases descend_nodes nd pr with (h | h) | ⟨hn, e0, e1⟩
  · exact absurd h ha0
  · exact absurd h hb0
  · rw [e0] at hau
    rw [e1] at hbu
    have hau' : under (2 * nd + 0) a := hau
    refine Or.inr (Or.inr ⟨fun hc => ?_, fun hc => ?_⟩)
    · have := under_sib (by omega) a (i := 0) (j := 1) (by omega) (by omega) hau' (under_trans hbu hc)
      omega
    · have := under_sib (by omega) b (i := 0) (j := 1) (by omega) (by omega) (under_trans hau' hc) hbu
      omega

/-- What the loop of the gate of `+mede` leaves at a soft label, from the state `s` to `s'`: the immediates
`KB` in front of the block of the bond, the immediates `KH` into new registers in front of the head of the call,
the records `R` at the call, and the cut relation: the cut of the constant against the need at the place
`(nd, pr)` is that of the recorded atoms, up to `KB`. -/
structure LoopS (cal : List Nat) (sur : NeedOrd) (kk : Sock) (ned : Need) (som : Noun) (nd pr : Nat)
    (sp : SoftPart) (c : SoftCall) (s s' : GenSf TM) (KB KH : List (Nat × Noun)) (R : List Rec) : Prop where
  prep : Prep (fun y => if y = sp.o then immOps KB else if y = c.head then immOps KH else []) s.g s'.g
  sofp : s'.sofp = s.sofp
  soft : ∀ y, HoonMap.get s'.soft y = if y = sp.o then some { c with req := R ++ c.req } else HoonMap.get s.soft y
  kb : ∀ q ∈ KB, q.1 ∈ flattenNeed ned
  kh : ∀ q ∈ KH, s.g.re ≤ q.1 ∧ q.1 < s'.g.re
  khnd : (KH.map (·.1)).Nodup
  recs : ∀ z ∈ R, (∃ q ∈ KH, q.1 = z.1) ∧ ∀ r ∈ flattenNeed z.2.1, r ∈ flattenNeed ned
  cut : ∀ (u : Nat → Nat) (m : Regs), (∀ q ∈ KH, u q.1 = q.1 ∧ read q.1 m = some q.2) →
    ∃ AR, R.reverse.mapM (takeRec u m) = some AR ∧ (∀ t ∈ AR, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed ned) ∧
      CutRel cal KB (softCut sur kk ned som nd pr) (cutAll sur kk AR)
  /-- a record is a part of the need at the place that the halves go down to (since 2026-12-21, run 33) -/
  shp : ∀ Sh : Nat → Need → Nat → Prop, HalvesClosed Sh → Sh nd ned pr → ∀ z ∈ R, Sh z.2.2.1 z.2.1 z.2.2.2
  /-- the nodes of the records are apart (fact (N) within the loop; since 2026-12-21, run 33) -/
  nod : R.Pairwise fun a b => NApart a.2.2.1 b.2.2.1
  /-- no immediate in front of the block of the bond is into a register of the need of a record: an immediate is
  at a leaf of the need where the constant is cut, a record at a leaf where it is an atom against a cell, and a
  need names a register once (since 2026-12-21, run 34, for (BOND-POS)) -/
  apart : ∀ q ∈ KB, ∀ z ∈ R, q.1 ∉ flattenNeed z.2.1
  /-- (REC-W), since 2026-12-22 (run 40): the registers of the needs of the records are distinct, when the need
  names no register twice (the records are at leaves of the need that are apart) -/
  rdis : (flattenNeed ned).Nodup → (R.reverse.flatMap fun z => flattenNeed z.2.1).Nodup
  /-- (REQ-PRE), since 2026-12-23 (run 43): the prefix of a record is not 0 -/
  rpre : ∀ z ∈ R, z.2.2.2 ≠ 0

theorem takeRec_one {u : Nat → Nat} {m : Regs} {r : Nat} {v : Noun} {ned : Need} {nd pr : Nat}
    (hu : u r = r) (hr : read r m = some v) (hl : noLax ned = true) :
    ([(r, ned, nd, pr)] : List Rec).reverse.mapM (takeRec u m) = some [⟨v, ned, [], nd, pr⟩] := by
  simp [takeRec, hu, hr, hl]

theorem cutAll_rec_one (sur : NeedOrd) (kk : Sock) (v : Noun) (ned : Need) (nd pr : Nat) :
    cutAll sur kk [⟨v, ned, [], nd, pr⟩] = (softCut sur kk ned v nd pr).map fun c => ⟨c.own ++ [], c.tries ++ []⟩ := by
  rw [cutAll_one]; rfl

/-- The atom step of the loop. -/
theorem loopS_atom (cal : List Nat) (sur : NeedOrd) (kk : Sock) {o n x nd pr : Nat} {ned : Need}
    {s s' : GenSf TM} {sp : SoftPart} {c : SoftCall}
    (h : crashNeedS o (Sum.inl n) ned x s = some ((), s')) (hd : s.g.drop = false)
    (hp : HoonMap.get s.sofp o = some sp) (hc : HoonMap.get s.soft sp.o = some c) (hne : c.head ≠ sp.o)
    (hpl : softRel sp.node sp.pre x = some (nd, pr) ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) (hl : noLax ned = true) :
    LoopS cal sur kk ned (Noun.atom n) nd pr sp c s s' [] [(s.g.re, Noun.atom n)] [(s.g.re, ned, nd, pr)] := by
  obtain ⟨nd', pr', hrel, hprep, hre, hsp, hso⟩ := crashNeedS_soft h hd hp hc
  have e : nd' = nd ∧ pr' = pr := by
    rcases hpl with hpl | ⟨hn, hp0⟩
    · rw [hpl] at hrel; cases hrel; exact ⟨rfl, rfl⟩
    · rw [hp0, softRel_pre0 hn] at hrel; cases hrel
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨hprep.congr (fun y => ?_), hsp, fun y => ?_, fun q hq => (by cases hq), fun q hq => ?_, (by simp),
    fun z hz => ?_, fun u m hm => ?_, fun Sh _ h z hz => ?_, List.pairwise_singleton _ _,
    fun q hq => (by cases hq), fun h => (by simpa using h), fun z hz => (by simp at hz; subst hz; exact softRel_pre_ne hrel)⟩
  · by_cases h1 : y = sp.o
    · subst h1; simp [hne.symm, immOps]
    · by_cases h2 : y = c.head
      · subst h2; simp [immOps, h1]
      · simp [h1, h2]
  · rw [hso, HoonMap.get_put]; rfl
  · simp only [List.mem_singleton] at hq; subst hq; simp only; omega
  · simp only [List.mem_singleton] at hz; subst hz
    exact ⟨⟨_, List.mem_singleton_self _, rfl⟩, fun r hr => hr⟩
  · obtain ⟨hu, hr⟩ := hm _ (List.mem_singleton_self _)
    refine ⟨_, takeRec_one hu hr hl, fun t ht r hr' => ?_, ?_⟩
    · simp only [List.mem_singleton] at ht; subst ht; exact hr'
    · rw [cutAll_rec_one]; exact CutRel.nil cal _
  · rw [List.mem_singleton.1 hz]; exact h

theorem softCall_req_req (c : SoftCall) (R1 R2 : List Rec) :
    ({ ({ c with req := R1 ++ c.req } : SoftCall) with req := R2 ++ (R1 ++ c.req) } : SoftCall) =
      { c with req := (R2 ++ R1) ++ c.req } := by
  rw [List.append_assoc]

/-- **Two loops one after the other** (the halves of a cell), after immediates `pre` in front of the block of
the bond: what they leave together. -/
theorem loopS_seq {cal : List Nat} {sur : NeedOrd} {kk : Sock} {p q ned : Need} {a b som : Noun}
    {nd pr nd1 pr1 nd2 pr2 : Nat} {sp : SoftPart} {c : SoftCall} {s0 s s1 s2 : GenSf TM}
    {pre KB1 KH1 KB2 KH2 : List (Nat × Noun)} {R1 R2 : List Rec}
    (h0 : Prep (fun y => if y = sp.o then immOps pre else []) s0.g s.g) (h0re : s.g.re = s0.g.re)
    (h0s : s.soft = s0.soft) (h0p : s.sofp = s0.sofp) (hne : c.head ≠ sp.o)
    (L1 : LoopS cal sur kk p a nd1 pr1 sp c s s1 KB1 KH1 R1)
    (L2 : LoopS cal sur kk q b nd2 pr2 sp { c with req := R1 ++ c.req } s1 s2 KB2 KH2 R2)
    (hpq : ∀ r ∈ flattenNeed p, r ∈ flattenNeed ned) (hqq : ∀ r ∈ flattenNeed q, r ∈ flattenNeed ned)
    (hpp : ∀ x ∈ pre, x.1 ∈ flattenNeed ned)
    (hcut : ∀ AR1 AR2, (∀ t ∈ AR1, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed p) →
      (∀ t ∈ AR2, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed q) →
      CutRel cal KB1 (softCut sur kk p a nd1 pr1) (cutAll sur kk AR1) →
      CutRel cal KB2 (softCut sur kk q b nd2 pr2) (cutAll sur kk AR2) →
      CutRel cal (KB2 ++ KB1 ++ pre) (softCut sur kk ned som nd pr) (cutAll sur kk (AR1 ++ AR2)))
    (hsh : ∀ Sh : Nat → Need → Nat → Prop, HalvesClosed Sh → Sh nd ned pr → Sh nd1 p pr1 ∧ Sh nd2 q pr2)
    (hcr : ∀ z2 ∈ R2, ∀ z1 ∈ R1, NApart z2.2.2.1 z1.2.2.1)
    (hdj : ∀ r ∈ flattenNeed p, r ∉ flattenNeed q)
    (hpn : ∀ x ∈ pre, x.1 ∉ flattenNeed p ∧ x.1 ∉ flattenNeed q)
    (hnp : (flattenNeed ned).Nodup → (flattenNeed p).Nodup)
    (hnq : (flattenNeed ned).Nodup → (flattenNeed q).Nodup) :
    LoopS cal sur kk ned som nd pr sp c s0 s2 (KB2 ++ KB1 ++ pre) (KH2 ++ KH1) (R2 ++ R1) := by
  have hre1 := L1.prep.re_le
  have hre2 := L2.prep.re_le
  refine ⟨((h0.trans L1.prep).trans L2.prep).congr (fun y => ?_), by rw [L2.sofp, L1.sofp, h0p], fun y => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_, fun z hz => ?_, fun u m hm => ?_, fun Sh hS h z hz => ?_, ?_,
    fun x hx z hz hm => ?_, fun hn => ?_, fun z hz => (List.mem_append.1 hz).elim (L2.rpre z) (L1.rpre z)⟩
  · by_cases h1 : y = sp.o
    · simp [h1, immOps_append]
    · by_cases h2 : y = c.head
      · subst h2; simp [hne, immOps_append]
      · simp [h1, h2]
  · rw [L2.soft, L1.soft]
    by_cases h1 : y = sp.o
    · rw [if_pos h1, if_pos h1, softCall_req_req]
    · rw [if_neg h1, if_neg h1, if_neg h1, h0s]
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hqq _ (L2.kb x hx)
      · exact hpq _ (L1.kb x hx)
    · exact hpp x hx
  · rcases List.mem_append.1 hx with hx | hx
    · have := L2.kh x hx; omega
    · have := L1.kh x hx; omega
  · rw [List.map_append, List.nodup_append]
    refine ⟨L2.khnd, L1.khnd, fun a ha b hb e => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    have := L2.kh x hx; have := L1.kh y hy; omega
  · rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨⟨q', hq', e⟩, hr⟩ := L2.recs z hz
      exact ⟨⟨q', List.mem_append.2 (Or.inl hq'), e⟩, fun r hr' => hqq _ (hr r hr')⟩
    · obtain ⟨⟨q', hq', e⟩, hr⟩ := L1.recs z hz
      exact ⟨⟨q', List.mem_append.2 (Or.inr hq'), e⟩, fun r hr' => hpq _ (hr r hr')⟩
  · obtain ⟨AR1, e1, r1, c1⟩ := L1.cut u m (fun x hx => hm x (List.mem_append.2 (Or.inr hx)))
    obtain ⟨AR2, e2, r2, c2⟩ := L2.cut u m (fun x hx => hm x (List.mem_append.2 (Or.inl hx)))
    refine ⟨AR1 ++ AR2, ?_, fun t ht r hr => ?_, hcut AR1 AR2 r1 r2 c1 c2⟩
    · rw [List.reverse_append, mapM_append_opt, e1, e2]; rfl
    · rcases List.mem_append.1 ht with ht | ht
      · exact hpq _ (r1 t ht r hr)
      · exact hqq _ (r2 t ht r hr)
  · obtain ⟨a1, a2⟩ := hsh Sh hS h
    rcases List.mem_append.1 hz with hz | hz
    · exact L2.shp Sh hS a2 z hz
    · exact L1.shp Sh hS a1 z hz
  · exact List.pairwise_append.2 ⟨L2.nod, L1.nod, hcr⟩
  · rcases List.mem_append.1 hz with hz | hz
    · have hzq := (L2.recs z hz).2 _ hm
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact L2.apart x hx z hz hm
        · exact hdj _ (L1.kb x hx) hzq
      · exact (hpn x hx).2 hzq
    · have hzp := (L1.recs z hz).2 _ hm
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact hdj _ hzp (L2.kb x hx)
        · exact L1.apart x hx z hz hm
      · exact (hpn x hx).1 hzp
  · rw [List.reverse_append, List.flatMap_append]
    refine List.nodup_append.2 ⟨L1.rdis (hnp hn), L2.rdis (hnq hn), fun a ha b hb hab => ?_⟩
    obtain ⟨z1, hz1, ha1⟩ := List.mem_flatMap.1 ha
    obtain ⟨z2, hz2, hb2⟩ := List.mem_flatMap.1 hb
    subst hab
    exact hdj a ((L1.recs z1 (List.mem_reverse.1 hz1)).2 a ha1) ((L2.recs z2 (List.mem_reverse.1 hz2)).2 a hb2)

theorem pegF_two (x : Nat) (hx : 1 ≤ x) : Hoon.pegF x 2 = 2 * x + 0 := by
  rw [Hoon.pegF]; simp; omega

theorem pegF_three (x : Nat) (hx : 1 ≤ x) : Hoon.pegF x 3 = 2 * x + 1 := by
  rw [Hoon.pegF]; simp; omega

/-- The place at a half. -/
theorem place_step {sp : SoftPart} {x nd pr : Nat} (hx : 1 ≤ x)
    (hpl : softRel sp.node sp.pre x = some (nd, pr) ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) {i : Nat} (hi : i < 2) :
    softRel sp.node sp.pre (2 * x + i) = some (descend (nd, pr) i) ∨ (sp.node ≠ 0 ∧ sp.pre = 0) := by
  rcases hpl with hpl | h
  · by_cases hn : sp.node = 0
    · left
      have e : softRel sp.node sp.pre x = some (0, 1) := by unfold softRel; rw [if_pos hn]
      rw [hpl] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [descend_zero]
      unfold softRel; rw [if_pos hn]
    · by_cases h0 : sp.pre = 0
      · exact Or.inr ⟨hn, h0⟩
      · exact Or.inl (softRel_step hn (by omega) hx hi hpl)
  · exact Or.inr h

theorem descend_halves (np : Nat × Nat) :
    descend np 0 = ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1 ∧
      descend np 1 = ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2 := by
  unfold descend; simp

/-- The own registers of a cut are registers of the need. -/
theorem cutAll_own_in {sur : NeedOrd} {kk : Sock} {AR : List Taken} {ned : Need}
    (h : ∀ t ∈ AR, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed ned) :
    ∀ c, cutAll sur kk AR = some c → ∀ x ∈ c.own, x.1 ∈ flattenNeed ned := by
  intro c hc x hx
  obtain ⟨t, ht, hr⟩ := cutAll_own_regs hc x hx
  exact h t ht _ hr

theorem softCut_own_in {sur : NeedOrd} {kk : Sock} {ned : Need} {v : Noun} {nd pr : Nat} :
    ∀ c, softCut sur kk ned v nd pr = some c → ∀ x ∈ c.own, x.1 ∈ flattenNeed ned :=
  fun c hc x hx => (softCut_regs sur kk ned v nd pr c hc).1 x hx

/-- The cut of a cell against a cell of a need, from the cuts of the halves. -/
theorem cutRel_cell {cal : List Nat} {sur : NeedOrd} {kk : Sock} {p q : Need} {a b : Noun} {np : Nat × Nat}
    {KB1 KB2 pre : List (Nat × Noun)} {AR1 AR2 : List Taken} (X : Option Cut)
    (hX : X = (softCut sur kk p a (descend np 0).1 (descend np 0).2).bind fun x =>
      (softCut sur kk q b (descend np 1).1 (descend np 1).2).map fun y => ⟨pre ++ (x.own ++ y.own), x.tries ++ y.tries⟩)
    (hd : ∀ r ∈ flattenNeed p, r ∉ flattenNeed q) (Dp : Nat → Prop) (hdp1 : ∀ y, Dp y → y ∉ flattenNeed p)
    (hdp2 : ∀ y, Dp y → y ∉ flattenNeed q) (hkp : ∀ x ∈ pre, Dp x.1)
    (hpre : ∀ m m' y, y ∈ cal → Dp y → HoonMap.get (wr pre m) y = HoonMap.get (fillOwnC cal pre m') y)
    (hk1 : ∀ x ∈ KB1, x.1 ∈ flattenNeed p) (hk2 : ∀ x ∈ KB2, x.1 ∈ flattenNeed q)
    (r1 : ∀ t ∈ AR1, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed p) (r2 : ∀ t ∈ AR2, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed q)
    (c1 : CutRel cal KB1 (softCut sur kk p a (descend np 0).1 (descend np 0).2) (cutAll sur kk AR1))
    (c2 : CutRel cal KB2 (softCut sur kk q b (descend np 1).1 (descend np 1).2) (cutAll sur kk AR2)) :
    CutRel cal (KB2 ++ KB1 ++ pre) X (cutAll sur kk (AR1 ++ AR2)) := by
  rw [hX, cutAll_append]
  exact CutRel.comb c1 c2 (D1 := (· ∈ flattenNeed p)) (D2 := (· ∈ flattenNeed q)) (Dp := Dp) hd hdp1 hdp2 hk1 hk2
    hkp softCut_own_in softCut_own_in (cutAll_own_in r1) (cutAll_own_in r2)
    (fun c hc t ht r hr => (softCut_regs sur kk p _ _ _ c hc).2 t ht r hr)
    (fun c hc t ht r hr => (softCut_regs sur kk q _ _ _ c hc).2 t ht r hr) hpre

theorem loopS_nil (cal : List Nat) (sur : NeedOrd) (kk : Sock) (som : Noun) (nd pr : Nat) (sp : SoftPart)
    (c : SoftCall) (s : GenSf TM) (hc : HoonMap.get s.soft sp.o = some c) :
    LoopS cal sur kk Need.none som nd pr sp c s s [] [] [] := by
  refine ⟨(Prep.refl s.g).congr (fun y => ?_), rfl, fun y => ?_, fun q hq => (by cases hq),
    fun q hq => (by cases hq), List.nodup_nil, fun z hz => (by cases hz), fun u m _ => ⟨[], rfl,
    fun t ht => (by cases ht), ⟨rfl, fun m y _ => rfl, fun _ _ _ _ q hq => (by cases hq)⟩⟩,
    fun _ _ _ z hz => (by cases hz), List.Pairwise.nil, fun _ _ z hz => (by cases hz),
    fun _ => List.nodup_nil, fun z hz => (by cases hz)⟩
  · by_cases h1 : y = sp.o
    · simp [h1, immOps]
    · by_cases h2 : y = c.head <;> simp [h1, h2, immOps]
  · by_cases h1 : y = sp.o
    · subst h1; rw [if_pos rfl, hc]; simp
    · rw [if_neg h1]

theorem loopS_this (cal : List Nat) (sur : NeedOrd) (kk : Sock) {r : Nat} {som : Noun} {nd pr : Nat}
    {sp : SoftPart} {c : SoftCall} {s s' : GenSf TM} (hc : HoonMap.get s.soft sp.o = some c)
    (h : liftS (addOps sp.o [Pole.imm som r]) s = some ((), s')) (hd : s.g.drop = false) :
    LoopS cal sur kk (Need.this r) som nd pr sp c s s' [(r, som)] [] [] := by
  obtain ⟨g', h', rfl⟩ := liftS_some h
  refine ⟨(prep_addOps _ _ _ _ hd h').congr (fun y => ?_), rfl, fun y => ?_, fun q hq => ?_,
    fun q hq => (by cases hq), List.nodup_nil, fun z hz => (by cases hz), fun u m _ => ⟨[], rfl,
    fun t ht => (by cases ht), ⟨rfl, fun m y hy => ?_, fun t ht => (by cases ht)⟩⟩,
    fun _ _ _ z hz => (by cases hz), List.Pairwise.nil, fun _ _ z hz => (by cases hz),
    fun _ => List.nodup_nil, fun z hz => (by cases hz)⟩
  · by_cases h1 : y = sp.o
    · simp [h1, immOps]
    · by_cases h2 : y = c.head <;> simp [h1, h2, immOps]
  · by_cases h1 : y = sp.o
    · subst h1; rw [if_pos rfl, hc]; simp
    · rw [if_neg h1]
  · simp only [List.mem_singleton] at hq; subst hq; simp [flattenNeed]
  · show HoonMap.get (HoonMap.put (fillOwnC cal [] m) r (some som)) y =
      HoonMap.get (if cal.contains r then HoonMap.put m r (some som) else m) y
    by_cases hy' : y = r
    · subst hy'
      have : cal.contains y = true := List.contains_iff_mem.2 hy
      rw [if_pos this]; rfl
    · rw [HoonMap.get_put, if_neg hy']
      split
      · rw [HoonMap.get_put, if_neg hy']; rfl
      · rfl

/-- **The loop of the gate of `+mede` at a soft label** (Hoon line 5991, `+crash-need` line 6086): what it leaves
(`LoopS`), from the place `(nd, pr)` of the axis `x` of the constant. -/
theorem medeLoop_soft (cal : List Nat) (sur : NeedOrd) (kk : Sock) {o : Nat} {sp : SoftPart} :
    ∀ (ned : Need) (som : Noun) (x nd pr : Nat) (s s' : GenSf TM) (c : SoftCall),
    medeLoopS o sp.o true som ned x s = some ((), s') → s.g.drop = false → HoonMap.get s.sofp o = some sp →
    HoonMap.get s.soft sp.o = some c → c.head ≠ sp.o → 1 ≤ x →
    (softRel sp.node sp.pre x = some (nd, pr) ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) →
    noLax ned = true → (flattenNeed ned).Nodup →
    ∃ KB KH R, LoopS cal sur kk ned som nd pr sp c s s' KB KH R
  | Need.none, som, x, nd, pr, s, s', c, h, _, _, hc, _, _, _, _, _ => by
    have h' : some ((), s) = some ((), s') := by rw [← h]; cases som <;> rfl
    cases h'
    exact ⟨[], [], [], loopS_nil cal sur kk som nd pr sp c s hc⟩
  | Need.this r, som, x, nd, pr, s, s', c, h, hd, _, hc, _, _, _, _, _ => by
    have h' : liftS (addOps sp.o [Pole.imm som r]) s = some ((), s') := by rw [← h]; cases som <;> rfl
    exact ⟨_, _, _, loopS_this cal sur kk hc h' hd⟩
  | Need.lax _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _ => by simp [noLax] at hl
  | Need.pair p q, Noun.atom n, x, nd, pr, s, s', c, h, hd, hp, hc, hne, _, hpl, hl, _ =>
    ⟨_, _, _, loopS_atom cal sur kk h hd hp hc hne hpl hl⟩
  | Need.both r p q, Noun.atom n, x, nd, pr, s, s', c, h, hd, hp, hc, hne, _, hpl, hl, _ =>
    ⟨_, _, _, loopS_atom cal sur kk h hd hp hc hne hpl hl⟩
  | Need.pair p q, Noun.cell a b, x, nd, pr, s, s', c, h, hd, hp, hc, hne, hx, hpl, hl, hnd => by
    have h' : (medeLoopS o sp.o true a p (Hoon.pegF x 2) >>= fun _ => medeLoopS o sp.o true b q (Hoon.pegF x 3)) s =
        some ((), s') := h
    obtain ⟨u, s1, h1, h2⟩ := bind_some h'
    rw [pegF_two x hx] at h1
    rw [pegF_three x hx] at h2
    simp only [noLax, Bool.and_eq_true] at hl
    simp only [flattenNeed] at hnd
    obtain ⟨nd1, nh1, hdj⟩ := List.nodup_append.1 hnd
    obtain ⟨KB1, KH1, R1, L1⟩ := medeLoop_soft cal sur kk p a (2 * x + 0) (descend (nd, pr) 0).1
      (descend (nd, pr) 0).2 s s1 c h1 hd hp hc hne (by omega) (place_step hx hpl (by omega)) hl.1 nd1
    have hd1 : s1.g.drop = false := by have := congrArg Gen.drop L1.prep.rest; rw [this]; exact hd
    have hc1 : HoonMap.get s1.soft sp.o = some { c with req := R1 ++ c.req } := by rw [L1.soft, if_pos rfl]
    obtain ⟨KB2, KH2, R2, L2⟩ := medeLoop_soft cal sur kk q b (2 * x + 1) (descend (nd, pr) 1).1
      (descend (nd, pr) 1).2 s1 s' _ h2 hd1 (by rw [L1.sofp]; exact hp) hc1 hne (by omega)
      (place_step hx hpl (by omega)) hl.2 nh1
    refine ⟨KB2 ++ KB1 ++ [], KH2 ++ KH1, R2 ++ R1, loopS_seq ((Prep.refl s.g).congr (fun y => ?_)) rfl rfl rfl
      hne L1 L2 (fun r hr => List.mem_append.2 (Or.inl hr)) (fun r hr => List.mem_append.2 (Or.inr hr))
      (fun x hx => by cases hx) (fun AR1 AR2 r1 r2 c1 c2 => ?_)
      (fun Sh hS h => hS nd pr p q _ (Or.inl rfl) h)
      (fun z2 hz2 z1 hz1 => halves_cross
        (L1.shp _ (halvesClosed_under (descend (nd, pr) 0).1) (by
          by_cases h0 : (descend (nd, pr) 0).1 = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, under_refl _⟩) z1 hz1)
        (L2.shp _ (halvesClosed_under (descend (nd, pr) 1).1) (by
          by_cases h0 : (descend (nd, pr) 1).1 = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, under_refl _⟩) z2 hz2))
      (fun r h1 h2 => hdj r h1 r h2 rfl) (fun x hx => by cases hx) (fun _ => nd1) (fun _ => nh1)⟩
    · by_cases h1 : y = sp.o <;> simp [h1, immOps]
    · refine cutRel_cell (np := (nd, pr)) (pre := []) _ ?_ (fun r h1 h2 => hdj r h1 r h2 rfl) (fun _ => False)
        (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => by cases h) (fun _ _ _ _ h => h.elim)
        L1.kb L2.kb r1 r2 c1 c2
      obtain ⟨e0, e1⟩ := descend_halves (nd, pr)
      rw [e0, e1]
      rfl
  | Need.both r p q, Noun.cell a b, x, nd, pr, s, s', c, h, hd, hp, hc, hne, hx, hpl, hl, hnd => by
    have h' : (liftS (addOps sp.o [Pole.imm (C a b) r]) >>= fun _ =>
        (medeLoopS o sp.o true a p (Hoon.pegF x 2) >>= fun _ => medeLoopS o sp.o true b q (Hoon.pegF x 3))) s =
        some ((), s') := h
    obtain ⟨u0, s0, h0, h'⟩ := bind_some h'
    obtain ⟨g0, h0', rfl⟩ := liftS_some h0
    have hp0 := prep_addOps _ _ _ _ hd h0'
    obtain ⟨u, s1, h1, h2⟩ := bind_some h'
    rw [pegF_two x hx] at h1
    rw [pegF_three x hx] at h2
    simp only [noLax, Bool.and_eq_true] at hl
    simp only [flattenNeed, List.nodup_cons] at hnd
    obtain ⟨hr, hnd⟩ := hnd
    obtain ⟨nd1, nh1, hdj⟩ := List.nodup_append.1 hnd
    have hd0 : g0.drop = false := by have := congrArg Gen.drop hp0.rest; rw [this]; exact hd
    obtain ⟨KB1, KH1, R1, L1⟩ := medeLoop_soft cal sur kk p a (2 * x + 0) (descend (nd, pr) 0).1
      (descend (nd, pr) 0).2 ⟨g0, s.soft, s.sofp⟩ s1 c h1 hd0 hp hc hne (by omega) (place_step hx hpl (by omega))
      hl.1 nd1
    have hd1 : s1.g.drop = false := by have := congrArg Gen.drop L1.prep.rest; rw [this]; exact hd0
    have hc1 : HoonMap.get s1.soft sp.o = some { c with req := R1 ++ c.req } := by rw [L1.soft, if_pos rfl]
    obtain ⟨KB2, KH2, R2, L2⟩ := medeLoop_soft cal sur kk q b (2 * x + 1) (descend (nd, pr) 1).1
      (descend (nd, pr) 1).2 s1 s' _ h2 hd1 (by rw [L1.sofp]; exact hp) hc1 hne (by omega)
      (place_step hx hpl (by omega)) hl.2 nh1
    refine ⟨KB2 ++ KB1 ++ [(r, C a b)], KH2 ++ KH1, R2 ++ R1, loopS_seq (s0 := s) (s := ⟨g0, s.soft, s.sofp⟩) (hp0.congr (fun y => ?_))
      (addOps_re h0') rfl rfl hne L1 L2 (fun r hr => List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl hr)))
      (fun r hr => List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr hr)))
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self ..)
      (fun AR1 AR2 r1 r2 c1 c2 => ?_) (fun Sh hS h => hS nd pr p q _ (Or.inr ⟨r, rfl⟩) h)
      (fun z2 hz2 z1 hz1 => halves_cross
        (L1.shp _ (halvesClosed_under (descend (nd, pr) 0).1) (by
          by_cases h0 : (descend (nd, pr) 0).1 = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, under_refl _⟩) z1 hz1)
        (L2.shp _ (halvesClosed_under (descend (nd, pr) 1).1) (by
          by_cases h0 : (descend (nd, pr) 1).1 = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, under_refl _⟩) z2 hz2))
      (fun r h1 h2 => hdj r h1 r h2 rfl)
      (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact ⟨fun hm => hr (List.mem_append.2 (Or.inl hm)), fun hm => hr (List.mem_append.2 (Or.inr hm))⟩)
      (fun _ => nd1) (fun _ => nh1)⟩
    · by_cases h1 : y = sp.o <;> simp [h1, immOps]
    · refine cutRel_cell (np := (nd, pr)) (pre := [(r, C a b)]) _ ?_ (fun r h1 h2 => hdj r h1 r h2 rfl) (· = r)
        (fun y hy hy' => hr (by rw [← hy]; exact List.mem_append.2 (Or.inl hy')))
        (fun y hy hy' => hr (by rw [← hy]; exact List.mem_append.2 (Or.inr hy')))
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl) (fun m m' y hy hyr => ?_)
        L1.kb L2.kb r1 r2 c1 c2
      · obtain ⟨e0, e1⟩ := descend_halves (nd, pr)
        rw [e0, e1]
        rfl
      · subst hyr
        have : cal.contains y = true := List.contains_iff_mem.2 hy
        show HoonMap.get (HoonMap.put m y (some (C a b))) y =
          HoonMap.get (if cal.contains y then HoonMap.put m' y (some (C a b)) else m') y
        rw [if_pos this, HoonMap.get_put, HoonMap.get_put, if_pos rfl, if_pos rfl]

/-! ## 4. The gate of `+mede` at a soft label -/

theorem CutRel.of_cutR {cal : List Nat} {KB : List (Nat × Noun)} {X Z Y : Option Cut} (h1 : CutR cal X Z)
    (h2 : CutRel cal KB Z Y) : CutRel cal KB X Y := by
  cases X with
  | none =>
    cases Z with
    | none => exact h2
    | some _ => exact h1.elim
  | some cx =>
    cases Z with
    | none => exact h1.elim
    | some cz =>
      cases Y with
      | none => exact h2.elim
      | some cy =>
        obtain ⟨t1, o1⟩ := h1
        obtain ⟨t2, o2, k2⟩ := h2
        refine ⟨by rw [t2, t1], fun m y hy => ?_, fun t ht => k2 t (by rw [t1]; exact ht)⟩
        rw [o2 m y hy, fillOwnC_ownC cal cz.own, o1, ← fillOwnC_ownC]

/-- What the gate of `+mede` leaves at an entry at the soft label `o`: as `LoopS`, the label retired, and the
cut of the noun of the entry (the request at the label, `takePend`) against the recorded atoms up to `KB`. -/
structure GateS (cal : List Nat) (sur : NeedOrd) (kk : Sock) (T : Taken) (o : Nat) (sp : SoftPart) (c : SoftCall)
    (s s' : GenSf TM) (KB KH : List (Nat × Noun)) (R : List Rec) (D : Nat → Prop) : Prop where
  prep : Prep (fun y => if y = sp.o then immOps KB else if y = c.head then immOps KH else []) s.g s'.g
  sofp : s'.sofp = HoonMap.del s.sofp o
  soft : ∀ y, HoonMap.get s'.soft y = if y = sp.o then some { c with req := R ++ c.req } else HoonMap.get s.soft y
  kb : ∀ q ∈ KB, D q.1
  kh : ∀ q ∈ KH, s.g.re ≤ q.1 ∧ q.1 < s'.g.re
  khnd : (KH.map (·.1)).Nodup
  /-- the immediates in front of the block of the bond are into other registers than those in front of the head -/
  kbkh : ∀ q ∈ KB, ∀ q' ∈ KH, q.1 < q'.1
  recs : ∀ z ∈ R, (∃ q ∈ KH, q.1 = z.1) ∧ ∀ r ∈ flattenNeed z.2.1, D r
  /-- the registers of the needs of the records are other registers than those in front of the head (since
  2026-12-16 17:53 a register that `+sure-require-look` made receives a noun at the block of the bond) -/
  rkh : ∀ z ∈ R, ∀ r ∈ flattenNeed z.2.1, ∀ q' ∈ KH, r < q'.1
  cut : ∀ (u : Nat → Nat) (m : Regs), (∀ q ∈ KH, u q.1 = q.1 ∧ read q.1 m = some q.2) →
    ∃ AR, R.reverse.mapM (takeRec u m) = some AR ∧ (∀ t ∈ AR, ∀ r ∈ flattenNeed t.ned, D r) ∧
      CutRel cal KB (cutOne sur kk T) (cutAll sur kk AR)
  /-- no immediate in front of the block of the bond is into a register of the need of a record (since
  2026-12-21, run 34, for (BOND-POS)) -/
  apart : ∀ q ∈ KB, ∀ z ∈ R, q.1 ∉ flattenNeed z.2.1
  /-- (REC-W), since 2026-12-22 (run 40): the registers of the needs of the records are distinct -/
  rdis : (R.reverse.flatMap fun z => flattenNeed z.2.1).Nodup
  /-- (REQ-PRE), since 2026-12-23 (run 43): the prefix of a record is not 0 -/
  rpre : ∀ z ∈ R, z.2.2.2 ≠ 0

/-- **The gate of `+mede` at an entry at a soft label** (Hoon line 5975): `GateS` for the request at the label,
whose registers are those of the entry's need or new ones. -/
theorem medeGate_soft (cal : List Nat) (sur : NeedOrd) (kk : Sock) {som : Noun} {o : Nat} {su : Sure LS}
    {s s' : GenSf TM} {sp : SoftPart} {c : SoftCall} (h : medeGateS som o su s = some ((), s'))
    (hd : s.g.drop = false) (hp : HoonMap.get s.sofp o = some sp) (hc : HoonMap.get s.soft sp.o = some c)
    (hne : c.head ≠ sp.o) (hnl : noLax su.ned = true) (hnd : (flattenNeed su.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed su.ned, x < s.g.re) (hcal : ∀ r ∈ cal, r < s.g.re) :
    ∃ KB KH R, GateS cal sur kk ⟨som, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩ o sp c s s' KB KH R
      (fun x => x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) ∧
      ∃ ned' g1, sureRequireLook su s.g = some ((ned', []), g1) ∧ softLook sp su.lok = some true ∧
        (∀ Sh : Nat → Need → Nat → Prop, HalvesClosed Sh → (sp.node = 0 → Sh 0 ned' 1) →
          (sp.node ≠ 0 → Sh sp.node ned' sp.pre) →
          ∀ z ∈ R, Sh z.2.2.1 z.2.1 z.2.2.2) ∧ R.Pairwise fun a b => NApart a.2.2.1 b.2.2.1 := by
  unfold medeGateS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s1) := h0
  rw [hp] at h0'
  cases h0'
  obtain ⟨u, s2, hl, h⟩ := bind_some h
  obtain ⟨hlook, hs2⟩ := softLookA_some hl
  rw [hs2] at h
  obtain ⟨⟨ned', lop⟩, s3, h3, h⟩ := bind_some h
  obtain ⟨g1, h3', rfl⟩ := liftS_some h3
  dsimp only at h
  obtain ⟨hg1, hre1, hnd', hreg', _⟩ := sureRequireLook_sem su s.g g1 ned' lop h3' hnd hlt
  by_cases hl0 : lop = []
  · subst hl0
    rw [if_neg (by simp)] at h
    obtain ⟨u1, s4, h4, h⟩ := bind_some h
    obtain ⟨g4, h4', rfl⟩ := liftS_some h4
    have hd1 : g1.drop = false := by rw [hg1]; exact hd
    have hp4 := prep_addOps _ _ _ _ hd1 h4'
    have hd4 : g4.drop = false := by have := congrArg Gen.drop hp4.rest; rw [this]; exact hd1
    have hre4 : g4.re = g1.re := addOps_re h4'
    obtain ⟨u2, s5, h5, h⟩ := bind_some h
    obtain rfl := softEnd_some h
    obtain ⟨hcut, hnl'⟩ := sureRequireLook_cut cal sur kk su s.g g1 ned' h3' hcal sp hlook som
    rw [hnl] at hnl'
    -- the place at the axis 1
    obtain ⟨np, hnp, hcutnp, hnpv⟩ : ∃ np : Nat × Nat, (softRel sp.node sp.pre 1 = some np ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) ∧
        softCut sur kk ned' som np.1 np.2 = softCut sur kk ned' som sp.node sp.pre ∧
        ((sp.node = 0 ∧ np = (0, 1)) ∨ (sp.node ≠ 0 ∧ np = (sp.node, sp.pre))) := by
      by_cases hn : sp.node = 0
      · refine ⟨(0, 1), Or.inl (by unfold softRel; rw [if_pos hn]), ?_, Or.inl ⟨hn, rfl⟩⟩
        rw [hn, softCut_zero sur kk ned' som sp.pre]
      · by_cases h0 : sp.pre = 0
        · exact ⟨(sp.node, sp.pre), Or.inr ⟨hn, h0⟩, rfl, Or.inr ⟨hn, rfl⟩⟩
        · refine ⟨(sp.node, sp.pre), Or.inl ?_, rfl, Or.inr ⟨hn, rfl⟩⟩
          unfold softRel; rw [if_neg hn, gep_one (by omega)]; rfl
    obtain ⟨KB, KH, R, L⟩ := medeLoop_soft cal sur kk ned' som 1 np.1 np.2 ⟨g4, s.soft, s.sofp⟩ s5 c h5 hd4 hp hc
      hne (Nat.le_refl _) hnp hnl' hnd'
    have hre5 := L.prep.re_le
    have hD : ∀ x ∈ flattenNeed ned', x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s5.g.re) := by
      intro x hx
      rcases hreg' x hx with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h'.1, by simp only at hre5; omega⟩
    refine ⟨KB, KH, R, ⟨?_, by rw [L.sofp], L.soft, fun q hq => hD _ (L.kb q hq), fun q hq => ?_, L.khnd,
      fun q hq q' hq' => ?_,
      fun z hz => ⟨(L.recs z hz).1, fun r hr => hD _ ((L.recs z hz).2 r hr)⟩, fun z hz r hr q' hq' => ?_,
      fun u m hm => ?_, L.apart, L.rdis hnd', L.rpre⟩, ned', g1, h3', hlook, fun Sh hS h0 h1 z hz => L.shp Sh hS (by
        rcases hnpv with ⟨e0, e⟩ | ⟨e0, e⟩
        · rw [e]; exact h0 e0
        · rw [e]; exact h1 e0) z hz, L.nod⟩
    · have e : (⟨g1, s.soft, s.sofp⟩ : GenSf TM).g = { s.g with re := g1.re } := hg1
      have p1 : Prep (fun _ => []) s.g g1 := by rw [hg1]; exact Prep.re s.g _ hre1
      exact ((p1.trans hp4).trans L.prep).congr (fun y => by by_cases h1 : y = sp.o <;> simp [h1])
    · have := L.kh q hq; simp only at this ⊢; omega
    · have h1 := L.kh q' hq'
      simp only at h1
      rcases hreg' _ (L.kb q hq) with h' | h'
      · have := hlt _ h'; omega
      · omega
    · have h1 := L.kh q' hq'
      simp only at h1
      rcases hreg' _ ((L.recs z hz).2 r hr) with h' | h'
      · have := hlt _ h'; omega
      · omega
    · obtain ⟨AR, e, r, cr⟩ := L.cut u m hm
      refine ⟨AR, e, fun t ht x hx => hD _ (r t ht x hx), ?_⟩
      rw [hcutnp] at cr
      refine CutRel.of_cutR hcut ?_
      simpa only [cutOne, List.all_nil, if_true] using cr
  · rw [if_pos (by simp [hl0])] at h
    cases h

/-! ## 5. The hooks at the block of a bond, records and immediates for some of the nouns -/

theorem fillOwnC_out_cal (cal : List Nat) : ∀ (own : List (Nat × Noun)) (m : Regs) (x : Nat), x ∉ cal →
    HoonMap.get (fillOwnC cal own m) x = HoonMap.get m x
  | [], _, _, _ => rfl
  | y :: own, m, x, hx => by
    rw [fillOwnC_cons, fillOwnC_out_cal cal own _ x hx]
    split
    · rw [HoonMap.get_put, if_neg (fun e => hx (by rw [e]; exact List.contains_iff_mem.1 (by assumption)))]
    · rfl

theorem Loc.top {D : Nat → Prop} {f : Regs → Regs} (h : Loc D f) : Loc (fun _ => True) f :=
  h.mono (fun _ _ => trivial)

theorem wr_agree {N : Nat} : ∀ (K : List (Nat × Noun)) (m m' : Regs), Agree N m m' → Agree N (wr K m) (wr K m')
  | [], _, _, h => h
  | x :: K, m, m', h => wr_agree K _ _ (h.put _ _)

/-- A predicate of stores that is kept by a write into a register of `D` is kept by the nouns of a cut whose
registers are in `D`. -/
theorem fillOwn_keeps {D : Nat → Prop} {P : Regs → Prop}
    (h : ∀ m y v, P m → D y → P (HoonMap.put m y (some v))) : ∀ (own : List (Nat × Noun)) (m : Regs),
    (∀ x ∈ own, D x.1) → P m → P (fillOwn own m)
  | [], _, _, hm => hm
  | x :: own, m, hx, hm =>
    fillOwn_keeps h own _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (h m x.1 x.2 hm (hx x (List.mem_cons_self ..)))

/-- **The store after the cut at the block of a bond, two sides**: on the first side the cut of the recorded
nouns `A`, of the nouns `G` and of the rest; on the second side the same with the records whose cut is that of
`G` up to the immediates `KB`, which run after it.  Below `N` the two agree. -/
theorem fill_rec {N : Nat} {cal : List Nat} {KB : List (Nat × Noun)} {a a' : Regs} (hA : Agree N a a')
    {cA cG cAR cR : Cut} {DA DR TG : Nat → Prop}
    (lOA : Loc DA (fillOwnC cal cA.own)) (lTA : Loc DA (fillTries cA.tries))
    (lOR : Loc DR (fillOwnC cal cR.own)) (lTR : Loc DR (fillTries cR.tries))
    (lOG : Loc TG (fillOwnC cal cG.own)) (lTG : Loc TG (fillTries cG.tries))
    (lOAR : Loc (fun x => TG x ∨ N ≤ x) (fillOwnC cal cAR.own)) (lKB : Loc (fun x => TG x ∨ N ≤ x) (wr KB))
    (hDA : ∀ x, DA x → ¬ TG x) (hDR : ∀ x, DR x → ¬ TG x)
    (hown : ∀ m y, y ∈ cal → HoonMap.get (wr KB (fillOwnC cal cAR.own m)) y = HoonMap.get (fillOwnC cal cG.own m) y)
    (hkt : ∀ t ∈ cG.tries, ∀ r ∈ flattenNeed t.2.2, ∀ q ∈ KB, q.1 ≠ r)
    (hKN : ∀ q ∈ KB, q.1 ∈ cal ∨ N ≤ q.1) :
    Agree N (fillTries (cA.tries ++ (cG.tries ++ cR.tries)) (fillOwnC cal (cA.own ++ (cG.own ++ cR.own)) a))
      (wr KB (fillTries ((cA.tries ++ cG.tries) ++ cR.tries) (fillOwnC cal ((cA.own ++ cAR.own) ++ cR.own) a'))) := by
  intro x hx
  simp only [fillTries_append, fillOwnC_append]
  have lt := fillTries_loc cG.tries
  by_cases hg : TG x
  · have nA : ¬ DA x := fun h => hDA x h hg
    have nR : ¬ DR x := fun h => hDR x h hg
    -- the first side: only the parts of `G` write `x`
    have e1 : HoonMap.get (fillTries cR.tries (fillTries cG.tries (fillTries cA.tries (fillOwnC cal cR.own
        (fillOwnC cal cG.own (fillOwnC cal cA.own a)))))) x = HoonMap.get (fillTries cG.tries (fillOwnC cal cG.own a)) x := by
      rw [lTR.out _ x nR]
      refine lTG.loc _ _ x ?_
      rw [lTA.out _ x nA, lOR.out _ x nR]
      exact lOG.loc _ _ x (lOA.out a x nA)
    have e2 : HoonMap.get (wr KB (fillTries cR.tries (fillTries cG.tries (fillTries cA.tries (fillOwnC cal cR.own
        (fillOwnC cal cAR.own (fillOwnC cal cA.own a'))))))) x =
        HoonMap.get (wr KB (fillTries cG.tries (fillOwnC cal cAR.own a'))) x := by
      refine lKB.loc _ _ x ?_
      rw [lTR.out _ x nR]
      refine lTG.loc _ _ x ?_
      rw [lTA.out _ x nA, lOR.out _ x nR]
      exact lOAR.loc _ _ x (lOA.out a' x nA)
    rw [e1, e2]
    have hag : HoonMap.get (fillOwnC cal cG.own a') x = HoonMap.get (fillOwnC cal cG.own a) x :=
      lOG.loc _ _ x (hA x hx)
    have nK : x ∈ cal ∨ ¬ ∃ q ∈ KB, q.1 = x := by
      by_cases xc : x ∈ cal
      · exact Or.inl xc
      · exact Or.inr (fun ⟨q, hq, e⟩ => by
          rcases hKN q hq with h | h
          · exact xc (by rw [← e]; exact h)
          · omega)
    by_cases ht : ∃ t ∈ cG.tries, x ∈ flattenNeed t.2.2
    · have nk : ¬ ∃ q ∈ KB, q.1 = x := fun ⟨q, hq, e⟩ => by
        obtain ⟨t, htt, hr⟩ := ht
        exact hkt t htt x hr q hq e
      rw [(wr_loc KB).out _ x nk]
      refine lt.loc _ _ x ?_
      by_cases xc : x ∈ cal
      · rw [← hag, ← hown a' x xc, (wr_loc KB).out _ x nk]
      · rw [fillOwnC_out_cal cal _ _ x xc, fillOwnC_out_cal cal _ _ x xc]; exact hA x hx
    · have e3 : HoonMap.get (wr KB (fillTries cG.tries (fillOwnC cal cAR.own a'))) x =
          HoonMap.get (wr KB (fillOwnC cal cAR.own a')) x :=
        (wr_loc KB).loc _ _ x (lt.out _ x ht)
      rw [e3, lt.out _ x ht]
      rcases nK with xc | nk
      · rw [hown a' x xc, hag]
      · by_cases xc : x ∈ cal
        · rw [hown a' x xc, hag]
        · rw [(wr_loc KB).out _ x nk, fillOwnC_out_cal cal _ _ x xc, fillOwnC_out_cal cal _ _ x xc]; exact hA x hx
  · have ng : ¬ (TG x ∨ N ≤ x) := fun h => h.elim hg (by omega)
    rw [lKB.out _ x ng]
    have F := ((lOR.top.comp lTA.top).comp lTR.top)
    have e1 : HoonMap.get (fillTries cR.tries (fillTries cG.tries (fillTries cA.tries (fillOwnC cal cR.own
        (fillOwnC cal cG.own (fillOwnC cal cA.own a)))))) x =
        HoonMap.get (fillTries cR.tries (fillTries cA.tries (fillOwnC cal cR.own (fillOwnC cal cA.own a)))) x := by
      rw [lTR.loc _ _ x (lTG.out _ x hg)]
      exact F.loc _ _ x (lOG.out _ x hg)
    have e2 : HoonMap.get (fillTries cR.tries (fillTries cG.tries (fillTries cA.tries (fillOwnC cal cR.own
        (fillOwnC cal cAR.own (fillOwnC cal cA.own a')))))) x =
        HoonMap.get (fillTries cR.tries (fillTries cA.tries (fillOwnC cal cR.own (fillOwnC cal cA.own a')))) x := by
      rw [lTR.loc _ _ x (lTG.out _ x hg)]
      exact F.loc _ _ x (lOAR.out _ x ng)
    rw [e1, e2]
    exact fillTries_agree _ _ _ (fillTries_agree _ _ _ (fillOwnC_agree _ _ _ _ (fillOwnC_agree _ _ _ _ hA))) x hx

/-- **The hooks of two states at the block of the bond of a soft call**, the first with the nouns `G` among
the requests at its labels, the second without them, with the records `R` more at the call and the
immediates `KB` in front of the body of the block, when the cut of the recorded nouns is that of `G` up to `KB`
(`CutRel`), on every store that meets `P`. -/
theorem softX_respKR {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall} {KB : List (Nat × Noun)} {G : List Taken}
    {R : List Rec}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some { e with req := R ++ e.req })
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1)
    (hp : pend s rq o = (pend s' rq' o).map fun L => G ++ L)
    (hsrc : ∀ x ∈ e.req, unproxy s.g.cond x.1 < N)
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → e.pro < N)
    (hreq : ∀ x ∈ e.req, ∀ r ∈ flattenNeed x.2.1, r < N)
    (hpend : ∀ ts, pend s' rq' o = some ts → ∀ t ∈ ts, ∀ r ∈ flattenNeed t.ned, r < N)
    (hGN : ∀ x, TReg G x → x < N)
    (hR : ∀ a', P a' → ∃ AR, R.reverse.mapM (takeRec (unproxy s'.g.cond) a') = some AR ∧
      (∀ x, TReg AR x → TReg G x ∨ N ≤ x) ∧
      CutRel (List.range N) KB (cutAll e.sur e.b.less G) (cutAll e.sur e.b.less AR))
    (hKB : ∀ q ∈ KB, TReg G q.1 ∨ N ≤ q.1)
    (hPK : ∀ m, P m → P (wr KB m))
    (hPR : ∀ m y v, P m → (∃ z ∈ R, y ∈ flattenNeed z.2.1) → P (HoonMap.put m y (some v)))
    (hGr : ∀ x, TReg G x → ∀ y ∈ e.req, x ∉ flattenNeed y.2.1)
    (hGp : ∀ ts, pend s' rq' o = some ts → ∀ x, TReg G x → ¬ TReg ts x)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.RespK O scry N P J (immOps KB) (softX O scry s rq) (softX O scry s' rq') o := by
  have hrec : ∀ a a', Agree N a a' → e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a') =
      e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
    intro a a' hA
    refine mapM_congr_mem (fun x hx => ?_)
    unfold takeRec
    rw [hu x (List.mem_reverse.1 hx), read_agree hA (hsrc x (List.mem_reverse.1 hx))]
  have hsb : ∀ a', takenAt s' rq' o { e with req := R ++ e.req } a' =
      ((e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun x =>
        (R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).map fun y => x ++ y).bind fun x =>
          (pend s' rq' o).map fun b => x ++ b := by
    intro a'
    rw [takenAt_eq]
    show (((R ++ e.req).reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun x =>
      (pend s' rq' o).map fun b => x ++ b) = _
    rw [List.reverse_append, mapM_append_opt]
  constructor
  · intro st tr a a' hA hPa
    obtain ⟨AR, hAR, hARr, hcr⟩ := hR a' hPa
    simp only [softX, he, he', softFill]
    rw [hsb, takenAt_eq, hrec a a' hA, hp, hAR]
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases hRr : pend s' rq' o with
      | none => trivial
      | some Rr =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, cutAll_append]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcG : cutAll e.sur e.b.less G with
          | none =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => trivial
            | some _ => rw [hcAR] at hcr; exact hcr.elim
          | some cG =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => rw [hcAR] at hcr; exact hcr.elim
            | some cAR =>
              rw [hcAR] at hcr
              obtain ⟨ht, ho, hk⟩ := hcr
              cases hcR : cutAll e.sur e.b.less Rr with
              | none => trivial
              | some cR =>
                simp only [Option.map_some, Option.bind_some]
                refine ⟨_, A 0, runOps_lopS O scry st tr _ _ _ (lopS_immOps KB _), ?_, ?_⟩
                · rw [ht]
                  have hAr : ∀ x, TReg A1 x → x < N ∧ ¬ TReg G x := by
                    intro x ⟨t, htt, hx⟩
                    obtain ⟨y, hy, hn⟩ := takeRec_regs hA1 t htt
                    rw [hn] at hx
                    exact ⟨hreq y (List.mem_reverse.1 hy) x hx, fun hg => hGr x hg y (List.mem_reverse.1 hy) hx⟩
                  have hfr := fill_rec (cal := List.range N) hA (cut_own_loc _ hcA) (cut_tries_loc hcA)
                    (cut_own_loc _ hcR) (cut_tries_loc hcR)
                    (cut_own_loc _ hcG) (cut_tries_loc hcG)
                    ((cut_own_loc _ hcAR).mono (fun x hx => hARr x hx))
                    ((wr_loc KB).mono (fun x ⟨q, hq, e⟩ => by rw [← e]; exact hKB q hq))
                    (fun x hx => (hAr x hx).2) (fun x hx hg => hGp Rr hRr x hg hx) ho hk
                    (fun q _ => (Nat.lt_or_ge q.1 N).imp List.mem_range.2 id)
                  exact ((fillTries_agree _ _ _ (fillOwn_C _ a)).trans hfr).trans
                    (wr_agree KB _ _ (fillTries_agree _ _ _ (fillOwn_C _ a').symm))
                · refine hPK _ (hP _ _ ?_ (fillTries_above _ _ ?_))
                  · refine fillOwn_keeps (D := fun y => y < N ∨ ∃ z ∈ R, y ∈ flattenNeed z.2.1)
                      (fun m y v hm hy => ?_) _ a' (fun y hy => ?_) hPa
                    · rcases hy with hy | hy
                      · exact hP _ _ hm (Above.put N m y _ hy)
                      · exact hPR m y v hm hy
                    · rcases List.mem_append.1 hy with hy | hy
                      · rcases List.mem_append.1 hy with hy | hy
                        · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hcA y hy
                          obtain ⟨z, hz, hn⟩ := takeRec_regs hA1 tk htk
                          rw [hn] at hr'
                          exact Or.inl (hreq z (List.mem_reverse.1 hz) _ hr')
                        · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hcAR y hy
                          obtain ⟨z, hz, hn⟩ := takeRec_regs hAR tk htk
                          rw [hn] at hr'
                          exact Or.inr ⟨z, List.mem_reverse.1 hz, hr'⟩
                      · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hcR y hy
                        exact Or.inl (hpend Rr hRr tk htk _ hr')
                  intro t htt r hr
                  rw [ht] at htt
                  rcases List.mem_append.1 htt with htt | htt
                  · rcases List.mem_append.1 htt with htt | htt
                    · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hcA t htt r hr
                      obtain ⟨y, hy, hn⟩ := takeRec_regs hA1 tk htk
                      rw [hn] at hr'
                      exact hreq y (List.mem_reverse.1 hy) r hr'
                    · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hcG t htt r hr
                      exact hGN r ⟨tk, htk, hr'⟩
                  · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hcR t htt r hr
                    exact hpend Rr hRr tk htk r hr'
  · intro st tr a a' hA hPa
    obtain ⟨AR, hAR, _, hcr⟩ := hR a' hPa
    simp only [softX, he, he']
    rw [softJump_eq, softJump_eq, hsb, takenAt_eq, hrec a a' hA, hp, hAR]
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases hRr : pend s' rq' o with
      | none => trivial
      | some Rr =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, cutAll_append]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcG : cutAll e.sur e.b.less G with
          | none =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => trivial
            | some _ => rw [hcAR] at hcr; exact hcr.elim
          | some cG =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => rw [hcAR] at hcr; exact hcr.elim
            | some cAR =>
              rw [hcAR] at hcr
              obtain ⟨ht, _, _⟩ := hcr
              cases hcR : cutAll e.sur e.b.less Rr with
              | none => trivial
              | some cR =>
                simp only [Option.map_some, Option.bind_some]
                rw [ht, List.append_assoc]
                exact jumpTom_rel hP O scry e hned hpro J hJ st tr a a' hA hPa _

/-- **The nouns of two requests at labels of one call**, apart in their registers: the relation of the cuts of
the lists from those of the parts (for the walk over the entries of a need). -/
theorem CutRel.append {cal : List Nat} {sur : NeedOrd} {k : Sock} {KB1 KB2 : List (Nat × Noun)}
    {G1 G2 AR1 AR2 : List Taken} {D1 D2 : Nat → Prop}
    (h1 : CutRel cal KB1 (cutAll sur k G1) (cutAll sur k AR1))
    (h2 : CutRel cal KB2 (cutAll sur k G2) (cutAll sur k AR2)) (hd : ∀ y, D1 y → ¬ D2 y)
    (hk1 : ∀ q ∈ KB1, D1 q.1) (hk2 : ∀ q ∈ KB2, D2 q.1)
    (hg1 : ∀ x, TReg G1 x → D1 x) (hg2 : ∀ x, TReg G2 x → D2 x)
    (ha1 : ∀ x, TReg AR1 x → D1 x) (ha2 : ∀ x, TReg AR2 x → D2 x) :
    CutRel cal (KB2 ++ KB1) (cutAll sur k (G1 ++ G2)) (cutAll sur k (AR1 ++ AR2)) := by
  rw [cutAll_append, cutAll_append]
  have h := CutRel.comb (pre := []) (Dp := fun _ => False) h1 h2 hd (fun _ h => h.elim) (fun _ h => h.elim) hk1 hk2
    (fun _ h => by cases h)
    (fun c hc q hq => by obtain ⟨t, ht, hr⟩ := cutAll_own_regs hc q hq; exact hg1 _ ⟨t, ht, hr⟩)
    (fun c hc q hq => by obtain ⟨t, ht, hr⟩ := cutAll_own_regs hc q hq; exact hg2 _ ⟨t, ht, hr⟩)
    (fun c hc q hq => by obtain ⟨t, ht, hr⟩ := cutAll_own_regs hc q hq; exact ha1 _ ⟨t, ht, hr⟩)
    (fun c hc q hq => by obtain ⟨t, ht, hr⟩ := cutAll_own_regs hc q hq; exact ha2 _ ⟨t, ht, hr⟩)
    (fun c hc t ht r hr => by obtain ⟨tk, htk, hr'⟩ := cutAll_regs hc t ht r hr; exact hg1 _ ⟨tk, htk, hr'⟩)
    (fun c hc t ht r hr => by obtain ⟨tk, htk, hr'⟩ := cutAll_regs hc t ht r hr; exact hg2 _ ⟨tk, htk, hr'⟩)
    (fun _ _ _ _ h => h.elim)
  rw [List.append_nil] at h
  exact h

/-- One request at a label: the cut of the list of its noun is that of its noun. -/
theorem CutRel.one {cal : List Nat} {sur : NeedOrd} {k : Sock} {KB : List (Nat × Noun)} {T : Taken}
    {AR : List Taken} (h : CutRel cal KB (cutOne sur k T) (cutAll sur k AR)) :
    CutRel cal KB (cutAll sur k [T]) (cutAll sur k AR) := by
  rw [cutAll_one]
  cases hT : cutOne sur k T with
  | none => rw [hT] at h; exact h
  | some c =>
    rw [hT] at h
    cases hA : cutAll sur k AR with
    | none => rw [hA] at h; exact h.elim
    | some cA =>
      rw [hA] at h
      obtain ⟨t, o, kt⟩ := h
      exact ⟨by simp [t], fun m y hy => by simp only [List.append_nil]; exact o m y hy,
        fun t' ht' => kt t' (by simpa using ht')⟩

/-! ## 6. The run with ops in front of the heads of soft calls -/

theorem ORel.toQ {R : Regs → Regs → Prop} {J : Jmp → Prop} {Q : Regs → Jmp → Regs → Jmp → Prop}
    (hQ : ∀ m j m', R m m' → J j → Q m j m' j) {a b : Option (BOut σ)} (h : ORel R J a b) : ORel2 Q a b := by
  cases a with
  | none =>
    cases b with
    | none => trivial
    | some y => exact h.elim
  | some x =>
    cases b with
    | none => exact h.elim
    | some y =>
      cases x with
      | inl r =>
        cases y with
        | inl r' => exact h
        | inr _ => exact h.elim
      | inr x =>
        obtain ⟨st, m, tr, j⟩ := x
        cases y with
        | inl _ => exact h.elim
        | inr y =>
          obtain ⟨st', m', tr', j'⟩ := y
          obtain ⟨e1, e2, e3, hR, hJ⟩ := h
          subst e1; subst e2; subst e3
          exact ⟨rfl, rfl, hQ m j m' hR hJ⟩

/-- **The run of a code with ops `K` in front of its blocks against the run of the code without them, when a
block of a bond (`B`) is entered from the head of its call only**: at a block `x` that is no block of a bond the
hooks do nothing and the ops `K x` meet the requests at `x` and leave `Pout x`; a jump from `x` to the block of a
bond `y` carries `Pout x` to `PB y`; at the block of a bond the hooks respect the stores up to `K y` (`Hook.RespK`)
on stores that meet `PB y`, and no jump leaves it for the block of a bond. -/
theorem runSoft_heads {N : Nat} (C B : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ}
    (K : Nat → List Pole) {rq rq' : List Req} (PB Pout : Nat → Regs → Prop)
    (hPB : ∀ x, Stable N (PB x)) (hPout : ∀ x, Stable N (Pout x))
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hsucc : ∀ x b, C x → ¬ B x → HoonMap.get bl x = some b → ∀ j ∈ Opt.getJmps b.fin, B j.there →
      ∀ m, Pout x m → PB j.there m)
    (hE : ∀ x, C x → ¬ B x → (HoonMap.get bl x).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree N a a' → EntryRel O scry N (Pout x) (K x) st tr (fills a (rq.filter (·.o == x))) a'
        (rq'.filter (·.o == x)))
    (hX : ∀ x, C x → ¬ B x → X.Inert x ∧ X'.Inert x)
    (hXB : ∀ x, C x → B x → Hook.RespK O scry N (PB x) (fun j => C j.there ∧ j.args = [] ∧ ¬ B j.there) (K x) X X' x)
    (hEB : ∀ x, C x → B x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → PB x a' →
      EntryRel O scry N (PB x) [] st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (hBs : ∀ x b, C x → B x → HoonMap.get bl x = some b → ∀ j ∈ Opt.getJmps b.fin, ¬ B j.there)
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hj : C j.there) (hja : ∀ r ∈ j.args.filterMap id, r < N)
    (hA : Agree N m m') (hPj : B j.there → PB j.there m') :
    runSoft O bl X rq scry st m tr j = runSoft O bl' X' rq' scry st m' tr j := by
  refine runSoft_sim2 (fun a i a' i' => i' = i ∧ C i.there ∧ (∀ r ∈ i.args.filterMap id, r < N) ∧ Agree N a a' ∧
    (B i.there → PB i.there a')) ?_ st m m' tr j j ⟨rfl, hj, hja, hA, hPj⟩
  intro a i a' i' hQ st tr
  obtain ⟨e, hC, hia, hA, hPi⟩ := hQ
  rw [e, hbl _ hC]
  cases hb : HoonMap.get bl i.there with
  | none => trivial
  | some b =>
    obtain ⟨hrb, hcl⟩ := hreg _ b hC hb
    simp only [Option.map_some, Option.bind_some]
    rw [stepX_rest, stepX_rest]
    by_cases hB : B i.there
    · have hP0 := hPi hB
      rcases (evalPass_agree i.args b.par a a' hA hia hrb.par).cases with ⟨e1, e2⟩ | ⟨c, c', e1, e2, hA', _, hV'⟩
      · rw [e1, e2]; trivial
      · rw [e1, e2]
        have h := blockRestX_respK (hPB _) O scry (hXB _ hC hB) b hrb.body hrb.fin _ _ st tr c c'
          (hEB _ hC hB st tr c c' hA' ((hPB _) _ _ hP0 hV'))
        refine ORel.toQ (fun m1 j1 m1' hR hJ => ⟨rfl, ?_, ?_, hR.1, fun hb1 => ?_⟩) h
        · rcases hJ with hJ | hJ
          · exact hcl j1 hJ
          · exact hJ.1
        · rcases hJ with hJ | hJ
          · exact fun r hr => hrb.fin r (jmpRegs_finRegs hJ r hr)
          · intro r hr; rw [hJ.2.1] at hr; cases hr
        · rcases hJ with hJ | hJ
          · exact absurd hb1 (hBs _ b hC hB hb j1 hJ)
          · exact absurd hb1 hJ.2.2
    · rcases (evalPass_agree i.args b.par a a' hA hia hrb.par).cases with ⟨e1, e2⟩ | ⟨c, c', e1, e2, hA', _, _⟩
      · rw [e1, e2]; trivial
      · rw [e1, e2]
        have h := blockRestX_pre (hPout i.there) (fun _ => False) O scry K i.there (Or.inl (hX _ hC hB)) b hrb.body
          hrb.fin _ _ st tr c c' (hE _ hC hB (by rw [hb]; rfl) st tr c c' hA')
        refine ORel.toQ (fun m1 j1 m1' hR hJ => ?_) h
        rcases hJ with hJ | hJ
        · exact ⟨rfl, hcl j1 hJ, fun r hr => hrb.fin r (jmpRegs_finRegs hJ r hr), hR.1,
            fun hb1 => hsucc _ b hC hB hb j1 hJ hb1 _ hR.2⟩
        · exact hJ.1.elim

/-! ## 7. (DOM) -/

/-- **(DOM)** of SPEC-SOFT section 4 is the structure `SoftDom` of `RunHop`, a field of `StOK` since the fold
(Fable, 2026-12-16).  Its clause `pred`, read over the unproxied code and the jumps of a terminator, as the run
of the machine sees them. -/
theorem SoftDom.predU {s : GenSf TM} (h : SoftDom s) (x : Nat) (b : Blob)
    (hb : HoonMap.get (unpM s.g) x = some b) (j : Jmp) (hj : j ∈ Opt.getJmps b.fin) (c : SoftCall)
    (hc : HoonMap.get s.soft j.there = some c) : c.head = x ∧ HoonMap.get s.soft x = none := by
  rw [get_unpM] at hb
  cases hb0 : HoonMap.get s.g.blocks x with
  | none => rw [hb0] at hb; cases hb
  | some b0 =>
    rw [hb0] at hb
    have hbe : renBlob (unproxy s.g.cond) b0 = b := Option.some.inj hb
    refine h.pred x b0 hb0 j.there ?_ c hc
    have : j.there ∈ finTargets b.fin := by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj
    rw [← hbe] at this
    simpa only [renBlob, finTargets_renFin] using this

end Formalization.SkaModel.RunSpec
