import lemmas.RunS.RunKern

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The cut of a noun for a soft call, against `+sure-require-look` and `+soft-ask` (track RN1, 2026-12-15)

`+kern` at a soft entry (Hoon line 5124) turns the looks of the entry into registers (`+sure-require-look`) and
records the need with `+soft-ask`.  `RunS` cuts a recorded request with no looks, and a request at a soft label
with its looks.  This file shows that the two cuts are the same, up to the registers that stand for looks.

1. Axes: `Under a b` (the axis `b` is strictly under `a`), `+gep` against it (`gep_out`, `gep_one`), `+cap` and
   `+mas` against it (`under_mas`).
2. `CutR`: two cuts that give the same tries and the same nouns to the registers of the callee's need.
   `lookPath_cut`, `lookFold_cut`, `sureRequireLook_cut`: **the cut of a noun for the need with registers at
   its looks is the cut of the noun for the need, on a noun that has a part at every look**, when no look is
   strictly inside the node (`LookOK`, what `+soft-look` asserts).
3. `softRel_one`, `softCut_zero`: the place that `+soft-ask` records at the axis 1 is the place of the label.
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

theorem metF0_pos (x : Nat) (h : 0 < x) : Hoon.metF 0 x = Hoon.metF 0 (x / 2) + 1 := by
  rw [Hoon.metF]
  simp [Nat.pos_iff_ne_zero.1 h]

theorem metF0_div_pow : ∀ (k x : Nat), 1 ≤ x / 2 ^ k → Hoon.metF 0 x = Hoon.metF 0 (x / 2 ^ k) + k := by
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
    rw [metF0_pos x (by omega), ih (x / 2) hx]
    omega

theorem div_pow_one1 (b : Nat) (hb : 1 ≤ b) : ∃ k, b / 2 ^ k = 1 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h1 : b = 1
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨k, hk⟩ := ih (b / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      exact hk

/-- The axis `b` is strictly under the axis `a`. -/
def Under (a b : Nat) : Prop := ∃ k, 1 ≤ k ∧ b / 2 ^ k = a

theorem two_le_pow {k : Nat} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  simpa using this

/-- An axis from 2 on is strictly under the axis 1. -/
theorem under_one {b : Nat} (hb : 2 ≤ b) : Under 1 b := by
  obtain ⟨k, hk⟩ := div_pow_one1 b (by omega)
  refine ⟨k, ?_, hk⟩
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp at hk; omega
  · exact h

/-- **What `+soft-look` checks of one look**: `+gep` answers `~` or `[~ 1]`, so the look is not strictly under
the prefix. -/
theorem gep_out {a b : Nat}
    (h : (gep a b).map (fun d => match d with
      | Option.none => true
      | some d => decide (d = 1)) = some true) : ¬ Under a b := by
  intro ⟨k, hk, hu⟩
  unfold gep at h
  by_cases a0 : a = 0
  · simp [a0] at h
  by_cases b0 : b = 0
  · simp [b0] at h
  simp only [a0, b0, if_false] at h
  by_cases ab : a = b
  · subst ab
    have : a / 2 ^ k < a := Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))
    omega
  rw [if_neg ab] at h
  by_cases ba : b < a
  · have : b / 2 ^ k ≤ b := Nat.div_le_self _ _
    omega
  rw [if_neg ba] at h
  have hm := metF0_div_pow k b (by omega)
  rw [hu] at hm
  have hd : Hoon.metF 0 b - Hoon.metF 0 a = k := by omega
  simp only [hd, hu, ne_eq, not_true_eq_false, if_false, Option.map_some, Option.some.injEq,
    decide_eq_true_eq] at h
  have h1 : 2 ^ k ≤ (b &&& (2 ^ k - 1)) ||| 2 ^ k := Nat.right_le_or
  have h2 := two_le_pow hk
  omega

/-- `+gep` at the axis 1 answers the axis itself. -/
theorem gep_one {b : Nat} (hb : 1 ≤ b) : gep 1 b = some (some b) := by
  unfold gep
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases b1 : 1 = b
  · rw [if_pos b1, ← b1]
  rw [if_neg b1, if_neg (by omega)]
  obtain ⟨k, hk⟩ := div_pow_one1 b hb
  have hm := metF0_div_pow k b (by omega)
  rw [hk] at hm
  have h11 : Hoon.metF 0 1 = 1 := by rw [metF0_pos 1 (by omega)]; rw [Hoon.metF]; simp
  have hd : Hoon.metF 0 b - Hoon.metF 0 1 = k := by omega
  simp only [hd, hk, ne_eq, not_true_eq_false, if_false, Option.some.injEq]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm]
  have hmod : b % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have e := Nat.two_pow_add_eq_or_of_lt hmod 1
  rw [Nat.mul_one] at e
  rw [← e]
  have := Nat.div_add_mod b (2 ^ k)
  rw [hk] at this
  omega

theorem mas_four (a : Nat) (h : 4 ≤ a) : mas a = a % 2 + mas (a / 2) * 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [mas]

theorem cap_four (a : Nat) (h : 4 ≤ a) : cap a = cap (a / 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [cap]

/-- An axis from 2 on is its `+cap` and its `+mas`. -/
theorem capmas_inj : ∀ (a b : Nat), 2 ≤ a → 2 ≤ b → cap a = cap b → mas a = mas b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hc hm
    by_cases a4 : 4 ≤ a
    · by_cases b4 : 4 ≤ b
      · rw [mas_four a a4, mas_four b b4] at hm
        rw [cap_four a a4, cap_four b b4] at hc
        have := ih (a / 2) (by omega) (b / 2) (by omega) (by omega) hc (by omega)
        omega
      · rw [mas_four a a4] at hm
        have h1 := mas_pos (a / 2) (by omega)
        have : mas b = 1 := by
          rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl <;> simp [mas]
        omega
    · by_cases b4 : 4 ≤ b
      · rw [mas_four b b4] at hm
        have h1 := mas_pos (b / 2) (by omega)
        have : mas a = 1 := by
          rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl <;> simp [mas]
        omega
      · rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl <;>
          rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl <;> simp [cap] at hc ⊢

theorem mas_div : ∀ (k a b : Nat), 2 ≤ a → 2 ≤ b → cap a = cap b → mas b / 2 ^ k = mas a → b / 2 ^ k = a := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb hc hm
    simp only [Nat.pow_zero, Nat.div_one] at hm ⊢
    exact (capmas_inj a b ha hb hc hm.symm).symm
  | succ k ih =>
    intro a b ha hb hc hm
    have hma := mas_pos a ha
    have e : ∀ x, x / 2 ^ (k + 1) = x / 2 / 2 ^ k := fun x => by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    by_cases b4 : 4 ≤ b
    · rw [e] at hm ⊢
      rw [mas_four b b4] at hm
      have e2 : (b % 2 + mas (b / 2) * 2) / 2 = mas (b / 2) := by omega
      rw [e2] at hm
      exact ih a (b / 2) ha (by omega) (by rw [hc, cap_four b b4]) hm
    · have : mas b = 1 := by
        rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl <;> simp [mas]
      rw [this] at hm
      have h2 := two_le_pow (show 1 ≤ k + 1 by omega)
      have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      omega

/-- Under the same `+cap`, an axis strictly under another has its `+mas` strictly under the `+mas` of the
other, and back. -/
theorem under_mas {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : cap a = cap b) (h : Under (mas a) (mas b)) :
    Under a b := by
  obtain ⟨k, hk, hu⟩ := h
  exact ⟨k, hk, mas_div k a b ha hb hc hu⟩

/-! ## 2. The cut for a need with registers at its looks -/

/-- The nouns that the registers of the callee's need (`cal`) receive. -/
def ownC (cal : List Nat) (own : List (Nat × Noun)) : List (Nat × Noun) := own.filter fun x => cal.contains x.1

theorem ownC_append (cal : List Nat) (a b : List (Nat × Noun)) : ownC cal (a ++ b) = ownC cal a ++ ownC cal b := by
  simp [ownC]

/-- Two cuts crash together, or give the same tries and the same nouns to the registers of the callee's need. -/
def CutR (cal : List Nat) : Option Cut → Option Cut → Prop
  | Option.none, Option.none => True
  | some c, some c' => c'.tries = c.tries ∧ ownC cal c'.own = ownC cal c.own
  | _, _ => False

theorem CutR.refl (cal : List Nat) (x : Option Cut) : CutR cal x x := by
  cases x with
  | none => trivial
  | some c => exact ⟨rfl, rfl⟩

theorem CutR.bind2 {cal : List Nat} {X X' Y Y' : Option Cut} (hx : CutR cal X X') (hy : CutR cal Y Y')
    (pre : List (Nat × Noun)) :
    CutR cal (X.bind fun x => Y.map fun y => ⟨pre ++ (x.own ++ y.own), x.tries ++ y.tries⟩)
      (X'.bind fun x => Y'.map fun y => ⟨pre ++ (x.own ++ y.own), x.tries ++ y.tries⟩) := by
  cases X with
  | none =>
    cases X' with
    | none => trivial
    | some _ => exact hx.elim
  | some x =>
    cases X' with
    | none => exact hx.elim
    | some x' =>
      cases Y with
      | none =>
        cases Y' with
        | none => trivial
        | some _ => exact hy.elim
      | some y =>
        cases Y' with
        | none => exact hy.elim
        | some y' =>
          obtain ⟨h1, h2⟩ := hx
          obtain ⟨h3, h4⟩ := hy
          refine ⟨?_, ?_⟩
          · show x'.tries ++ y'.tries = x.tries ++ y.tries
            rw [h1, h3]
          · show ownC cal (pre ++ (x'.own ++ y'.own)) = ownC cal (pre ++ (x.own ++ y.own))
            rw [ownC_append, ownC_append, ownC_append, ownC_append, h2, h4]

/-- A step of a chain of cuts: each next cut is the one before on a noun that has one more part. -/
theorem CutR.chain {cal : List Nat} {c1 c2 : Bool} {X Y Z : Option Cut}
    (h1 : CutR cal (if c1 then X else Option.none) Y) (h2 : CutR cal (if c2 then Y else Option.none) Z) :
    CutR cal (if (c1 && c2) then X else Option.none) Z := by
  cases c1 <;> cases c2 <;> cases X <;> cases Y <;> cases Z <;> simp_all [CutR]

/-- The look at `axe` is not strictly inside the node: no part of the noun is the callee's (`node` is 0), or the
axis is not strictly under the prefix. -/
def LookOK (node pre axe : Nat) : Prop := node = 0 ∨ ¬ Under pre axe

/-- With a look from 2 on, the noun itself is not at a node. -/
theorem LookOK.top {node pre axe : Nat} (h : LookOK node pre axe) (h2 : 2 ≤ axe) : ¬ (node ≠ 0 ∧ pre = 1) := by
  rintro ⟨hn, rfl⟩
  rcases h with h | h
  · exact hn h
  · exact h (under_one h2)

theorem LookOK.head {node pre axe : Nat} (h : LookOK node pre axe) (h2 : 2 ≤ axe) (hc : cap axe = 2) :
    LookOK ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 ((softHalves node pre).getD ((0, 1), (0, 1))).1.2
      (mas axe) := by
  unfold softHalves
  by_cases hn : node = 0
  · rw [if_pos hn]; exact Or.inl rfl
  rw [if_neg hn]
  by_cases hp1 : pre = 1
  · exact absurd ⟨hn, hp1⟩ (h.top h2)
  rw [if_neg hp1]
  by_cases hp0 : pre = 0
  · rw [if_pos hp0]; exact Or.inl rfl
  rw [if_neg hp0]
  by_cases hcp : cap pre = 2
  · rw [if_pos hcp]
    refine Or.inr fun hu => ?_
    rcases h with h | h
    · exact hn h
    · exact h (under_mas (by omega) h2 (by rw [hcp, hc]) hu)
  · rw [if_neg hcp]; exact Or.inl rfl

theorem LookOK.tail {node pre axe : Nat} (h : LookOK node pre axe) (h2 : 2 ≤ axe) (hc : cap axe = 3) :
    LookOK ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 ((softHalves node pre).getD ((0, 1), (0, 1))).2.2
      (mas axe) := by
  unfold softHalves
  by_cases hn : node = 0
  · rw [if_pos hn]; exact Or.inl rfl
  rw [if_neg hn]
  by_cases hp1 : pre = 1
  · exact absurd ⟨hn, hp1⟩ (h.top h2)
  rw [if_neg hp1]
  by_cases hp0 : pre = 0
  · rw [if_pos hp0]; exact Or.inl rfl
  rw [if_neg hp0]
  by_cases hcp : cap pre = 2
  · rw [if_pos hcp]; exact Or.inl rfl
  · rw [if_neg hcp]
    have hcp3 : cap pre = 3 := by rcases cap_cases pre (by omega) with e | e <;> simp_all
    refine Or.inr fun hu => ?_
    rcases h with h | h
    · exact hn h
    · exact h (under_mas (by omega) h2 (by rw [hcp3, hc]) hu)

/-- The noun that the register of a need receives whole, if it has one. -/
def optOwn : Option Nat → Noun → List (Nat × Noun)
  | Option.none, _ => []
  | some r, v => [(r, v)]

/-- The cut of a cell for a need that is no `%lax`: by the parts of the need (at every place, since the cut has a
try per cell). -/
theorem softCut_split3 (sur : NeedOrd) (k : Sock) (n : Need) (hn : n.isLax = false) (a b : Noun) (node pre : Nat) :
    softCut sur k n (Noun.cell a b) node pre =
      (softCut sur k (split3 n).2.1 a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2).bind fun x =>
        (softCut sur k (split3 n).2.2 b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2).map fun y =>
          ⟨optOwn (split3 n).1 (Noun.cell a b) ++ (x.own ++ y.own), x.tries ++ y.tries⟩ := by
  cases n with
  | none => simp [softCut, split3, optOwn]
  | this r => simp [softCut, split3, optOwn]
  | pair p q =>
    rw [softCut]
    rfl
  | both r p q =>
    rw [softCut]
    rfl
  | lax g r p q => simp [Need.isLax] at hn

theorem softCut_wrapN (sur : NeedOrd) (k : Sock) (o : Option Nat) (x t : Need) (a b : Noun) (node pre : Nat) :
    softCut sur k (wrapN o (Need.pair x t)) (Noun.cell a b) node pre =
      (softCut sur k x a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2).bind fun x' =>
        (softCut sur k t b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2).map fun y =>
          ⟨optOwn o (Noun.cell a b) ++ (x'.own ++ y.own), x'.tries ++ y.tries⟩ := by
  cases o with
  | none =>
    simp only [wrapN]
    rw [softCut]
    rfl
  | some r =>
    simp only [wrapN]
    rw [softCut]
    rfl

theorem softCut_wrapN_atom (sur : NeedOrd) (k : Sock) (o : Option Nat) (x t : Need) (j : Nat) (node pre : Nat)
    (ht : ¬ (node ≠ 0 ∧ pre = 1)) :
    softCut sur k (wrapN o (Need.pair x t)) (Noun.atom j) node pre = Option.none := by
  have ht' : ∀ c : Prop, ¬ (node ≠ 0 ∧ pre = 1 ∧ c) := fun c h => ht ⟨h.1, h.2.1⟩
  cases o with
  | none =>
    simp only [wrapN]
    rw [softCut, if_neg (ht' _)]
  | some r =>
    simp only [wrapN]
    rw [softCut, if_neg (ht' _)]

/-- The loop of `+sure-require-look` only puts ops in front of `lop`, and only `re-gen` grows. -/
theorem lookPath_ops : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    (∃ K, lop' = K ++ lop) ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re
  | axe, hax, n, lop, g, g', n', lop', h => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨⟨[], rfl⟩, rfl, Nat.le_succ _⟩
      | this r => cases h; exact ⟨⟨[], rfl⟩, rfl, Nat.le_refl _⟩
      | pair p q => cases h; exact ⟨⟨[], rfl⟩, rfl, Nat.le_refl _⟩
      | both r p q => cases h; exact ⟨⟨[], rfl⟩, rfl, Nat.le_refl _⟩
      | lax g0 r p q => cases h; exact ⟨⟨[], rfl⟩, rfl, Nat.le_refl _⟩
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        obtain ⟨⟨K, hK⟩, hg, hre⟩ := lookPath_ops axe hax (Need.this g.re) _ _ g' n' lop' h'
        have hre' : g.re + 1 ≤ g'.re := hre
        exact ⟨⟨K ++ laxWholeOps g.re g0 r hh t, by rw [hK, List.append_assoc]⟩, by rw [hg], by omega⟩
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          exact lookPath_ops (mas axe) hm _ lop g g1 x lop1 hx
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          exact lookPath_ops (mas axe) hm _ lop g g1 x lop1 hx
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

theorem laxWholeOps_ne (w g r : Nat) (h t : Need) : laxWholeOps w g r h t ≠ [] := by
  simp [laxWholeOps]

/-- **One looked-at axis, for the cut.**  When the loop of `+sure-require-look` adds no op (the look goes into
no `%lax` part), the cut of a noun for the result is the cut for the need on a noun that has the axis, for a
look that is not strictly inside the node.  The new registers are no registers of the callee's need. -/
theorem lookPath_cut (cal : List Nat) (sur : NeedOrd) (k : Sock) : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need)
    (lop : List Pole) (g g' : Gen TM) (n' : Need), lookPath n axe lop g = some ((n', lop), g') →
    (∀ r ∈ cal, r < g.re) → ∀ (v : Noun) (node pre : Nat), LookOK node pre axe →
    CutR cal (if (slot? axe v).isSome then softCut sur k n v node pre else Option.none)
      (softCut sur k n' v node pre) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro hax n lop g g' n' h hcal v node pre hlk
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      simp only [slot?_one, Option.isSome_some, if_true]
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, rfl⟩ := h
        simp only [softCut]
        refine ⟨rfl, ?_⟩
        show ownC cal [(g.re, v)] = ownC cal []
        simp only [ownC, List.filter_cons, List.filter_nil]
        have : cal.contains g.re = false := by
          rw [List.contains_eq_mem, decide_eq_false_iff_not]
          intro hm; have := hcal _ hm; omega
        rw [this]; rfl
      | this r => cases h; exact CutR.refl _ _
      | pair p q => cases h; exact CutR.refl _ _
      | both r p q => cases h; exact CutR.refl _ _
      | lax g0 r p q => cases h; exact CutR.refl _ _
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hml := mas_lt axe h2
      have htop := hlk.top h2
      by_cases hl : n.isLax = true
      · -- a look into a `%lax` part adds ops
        obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop), g') := h
        obtain ⟨⟨K, hK⟩, _, _⟩ := lookPath_ops axe hax (Need.this g.re) _ _ g' n' lop h'
        have hlen := congrArg List.length hK
        simp only [List.length_append] at hlen
        have : (laxWholeOps g.re g0 r hh t).length = 0 := by omega
        exact absurd (List.length_eq_zero_iff.1 this) (laxWholeOps_ne _ _ _ _ _)
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop1 g g1 x lop1 hx).1
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          rw [hcons]
          cases v with
          | atom j =>
            rw [slot?_cap h2, softCut_wrapN_atom sur k _ _ _ _ _ _ htop]
            trivial
          | cell a b =>
            rw [slot?_cap h2]
            simp only [hc, if_true]
            rw [softCut_wrapN sur k _ _ _ _ _ _ _, softCut_split3 sur k n hnl a b node pre]
            have IH := ih (mas axe) hml hm _ lop1 g g1 x hx hcal a _ _ (hlk.head h2 hc)
            have := CutR.bind2 IH (CutR.refl cal (softCut sur k (split3 n).2.2 b
              ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 ((softHalves node pre).getD ((0, 1), (0, 1))).2.2))
              (optOwn (split3 n).1 (Noun.cell a b))
            by_cases hs : (slot? (mas axe) a).isSome = true
            · simpa only [hs, if_true] using this
            · simpa only [hs, Bool.false_eq_true, if_false, Option.bind_none] using this
        · have hc3 : cap axe = 3 := by rcases cap_cases axe h2 with e | e <;> simp_all
          simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop1 g g1 x lop1 hx).1
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          rw [hcons]
          cases v with
          | atom j =>
            rw [slot?_cap h2, softCut_wrapN_atom sur k _ _ _ _ _ _ htop]
            trivial
          | cell a b =>
            rw [slot?_cap h2]
            simp only [hc, if_false]
            rw [softCut_wrapN sur k _ _ _ _ _ _ _, softCut_split3 sur k n hnl a b node pre]
            have IH := ih (mas axe) hml hm _ lop1 g g1 x hx hcal b _ _ (hlk.tail h2 hc3)
            cases hA : softCut sur k (split3 n).2.1 a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
                ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
            | none =>
              simp only [Option.bind_none]
              by_cases hs : (slot? (mas axe) b).isSome = true <;> simp [hs, CutR]
            | some xa =>
              simp only [Option.bind_some]
              have := CutR.bind2 (CutR.refl cal (some xa)) IH (optOwn (split3 n).1 (Noun.cell a b))
              simp only [Option.bind_some] at this
              by_cases hs : (slot? (mas axe) b).isSome = true
              · simpa only [hs, if_true] using this
              · simpa only [hs, Bool.false_eq_true, if_false, Option.map_none] using this


theorem noLax_wrapN (o : Option Nat) (x t : Need) : noLax (wrapN o (Need.pair x t)) = (noLax x && noLax t) := by
  cases o <;> simp [wrapN, noLax]

theorem noLax_split3 (n : Need) (hn : n.isLax = false) : noLax n = (noLax (split3 n).2.1 && noLax (split3 n).2.2) := by
  cases n <;> simp [noLax, split3, Need.isLax] at hn ⊢

/-- A look that adds no op keeps "the need holds no `%lax`". -/
theorem lookPath_noLax : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need),
    lookPath n axe lop g = some ((n', lop), g') → noLax n' = noLax n := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro hax n lop g g' n' h
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, rfl⟩ := h
        simp [noLax]
      | this r => cases h; rfl
      | pair p q => cases h; rfl
      | both r p q => cases h; rfl
      | lax g0 r p q => cases h; rfl
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hml := mas_lt axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop), g') := h
        obtain ⟨⟨K, hK⟩, _, _⟩ := lookPath_ops axe hax (Need.this g.re) _ _ g' n' lop h'
        have hlen := congrArg List.length hK
        simp only [List.length_append] at hlen
        have : (laxWholeOps g.re g0 r hh t).length = 0 := by omega
        exact absurd (List.length_eq_zero_iff.1 this) (laxWholeOps_ne _ _ _ _ _)
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop1 g g1 x lop1 hx).1
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          rw [hcons, noLax_wrapN, noLax_split3 n hnl, ih (mas axe) hml hm _ lop1 g g1 x hx]
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop1 g g1 x lop1 hx).1
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          rw [hcons, noLax_wrapN, noLax_split3 n hnl, ih (mas axe) hml hm _ lop1 g g1 x hx]

/-- The fold of `+sure-require-look` only puts ops in front, and only `re-gen` grows. -/
theorem lookFold_ops : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') →
    (∃ K, lop' = K ++ lop) ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re
  | [], n, lop, g, g', n', lop', h => by cases h; exact ⟨⟨[], rfl⟩, rfl, Nat.le_refl _⟩
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    obtain ⟨⟨K2, hK2⟩, hg2, hre2⟩ := lookFold_ops l n1 lop1 g1 g' n' lop' h
    have step : (∃ K, lop1 = K ++ lop) ∧ g1 = { g with re := g1.re } ∧ g.re ≤ g1.re := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨⟨[], rfl⟩, rfl, Nat.le_refl _⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          exact lookPath_ops a (by omega) n lop g g1 n1 lop1 hs
    obtain ⟨⟨K1, hK1⟩, hg1, hre1⟩ := step
    refine ⟨⟨K2 ++ K1, by rw [hK2, hK1, List.append_assoc]⟩, ?_, by omega⟩
    rw [hg2]
    conv => rhs; rw [hg1]
    rw [hg1]

/-- **The fold over the looks, for the cut.** -/
theorem lookFold_cut (cal : List Nat) (sur : NeedOrd) (k : Sock) : ∀ (l : List Nat) (n : Need) (lop : List Pole)
    (g g' : Gen TM) (n' : Need), lookFold l (n, lop) g = some ((n', lop), g') → (∀ r ∈ cal, r < g.re) →
    ∀ (v : Noun) (node pre : Nat), (∀ a ∈ l, LookOK node pre a) →
    CutR cal (if l.all (fun a => (slot? a v).isSome) then softCut sur k n v node pre else Option.none)
      (softCut sur k n' v node pre) ∧ noLax n' = noLax n
  | [], n, lop, g, g', n', h, _, v, node, pre, _ => by
    cases h
    refine ⟨?_, rfl⟩
    simp only [List.all_nil, if_true]
    exact CutR.refl _ _
  | a :: l, n, lop, g, g', n', h, hcal, v, node, pre, hlk => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    obtain ⟨⟨K2, hK2⟩, _, _⟩ := lookFold_ops l n1 lop1 g1 g' n' lop h
    have step : lop1 = lop ∧ g.re ≤ g1.re ∧
        CutR cal (if (slot? a v).isSome then softCut sur k n v node pre else Option.none)
          (softCut sur k n1 v node pre) ∧ noLax n1 = noLax n := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        refine ⟨rfl, Nat.le_refl _, ?_, rfl⟩
        simp only [slot?_one, Option.isSome_some, if_true]
        exact CutR.refl _ _
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          obtain ⟨⟨K1, hK1⟩, _, hre1⟩ := lookPath_ops a (by omega) n lop g g1 n1 lop1 hs
          have e : lop1 = lop := by
            rw [hK1] at hK2
            have hlen := congrArg List.length hK2
            simp only [List.length_append] at hlen
            have : K1.length = 0 := by omega
            rw [List.length_eq_zero_iff.1 this] at hK1
            exact hK1
          subst e
          exact ⟨rfl, hre1, lookPath_cut cal sur k a (by omega) n lop1 g g1 n1 hs hcal v node pre
            (hlk a List.mem_cons_self), lookPath_noLax a (by omega) n lop1 g g1 n1 hs⟩
    obtain ⟨rfl, hre1, hc1, hn1⟩ := step
    obtain ⟨hc2, hn2⟩ := lookFold_cut cal sur k l n1 lop1 g1 g' n' h
      (fun r hr => Nat.lt_of_lt_of_le (hcal r hr) hre1) v node pre (fun a' ha' => hlk a' (List.mem_cons_of_mem _ ha'))
    rw [List.all_cons]
    exact ⟨CutR.chain hc1 hc2, hn2.trans hn1⟩

theorem gep_out' {a b : Nat} (hne : gep a b ≠ Option.none) (h : ∀ d, gep a b = some (some d) → d = 1) :
    ¬ Under a b := by
  refine gep_out ?_
  cases hg : gep a b with
  | none => exact absurd hg hne
  | some d =>
    cases d with
    | none => rfl
    | some d => rw [h d hg]; rfl

theorem allO_true {f : Nat → Option Bool} : ∀ {l : List Nat}, allO f l = some true → ∀ a ∈ l, f a = some true
  | [], _, a, ha => by cases ha
  | b :: l, h, a, ha => by
    simp only [allO] at h
    cases hb : f b with
    | none => rw [hb] at h; cases h
    | some x =>
      rw [hb] at h
      cases x with
      | false => cases h
      | true =>
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hb
        · exact allO_true h a ha

/-- **What `+soft-look` asserts**: no look is strictly inside the node. -/
theorem softLook_ok {p : SoftPart} {lok : LS} (h : softLook p lok = some true) :
    ∀ a ∈ HoonSet.toList lok, LookOK p.node p.pre a := by
  intro a ha
  unfold softLook at h
  by_cases hn : p.node = 0
  · exact Or.inl hn
  · rw [if_neg hn] at h
    have := allO_true h a ha
    refine Or.inr (gep_out' (fun e => ?_) (fun d e => ?_))
    · rw [e] at this; cases this
    · rw [e] at this
      simpa using this

/-- **`+sure-require-look` with no op, for the cut**: the cut of a noun for the need with registers at the
looks, with no look, is the cut of the noun for the entry's need with its looks. -/
theorem sureRequireLook_cut (cal : List Nat) (sur : NeedOrd) (k : Sock) (su : Sure LS) (g g' : Gen TM)
    (ned' : Need) (h : sureRequireLook su g = some ((ned', []), g')) (hcal : ∀ r ∈ cal, r < g.re) (p : SoftPart)
    (hl : softLook p su.lok = some true) (v : Noun) :
    CutR cal (cutOne sur k ⟨v, su.ned, HoonSet.toList su.lok, p.node, p.pre⟩)
      (cutOne sur k ⟨v, ned', [], p.node, p.pre⟩) ∧ noLax ned' = noLax su.ned := by
  rw [sureRequireLook_eq] at h
  have := lookFold_cut cal sur k _ _ _ g g' ned' h hcal v p.node p.pre
    (fun a ha => softLook_ok hl a ((mem_looks a _).1 ha))
  simpa only [cutOne, List.all_nil, if_true, all_looks] using this

/-! ## 3. The place that `+soft-ask` records -/

/-- An axis that `+gep` gives is not 0. -/
theorem gep_pos {a b r : Nat} (h : gep a b = some (some r)) : r ≠ 0 := by
  unfold gep at h
  by_cases a0 : a = 0
  · simp [a0] at h
  by_cases b0 : b = 0
  · simp [b0] at h
  simp only [a0, b0, if_false] at h
  by_cases ab : a = b
  · simp only [ab, if_true, Option.some.injEq] at h; omega
  rw [if_neg ab] at h
  by_cases ba : b < a
  · simp [ba] at h
  rw [if_neg ba] at h
  generalize hd : Hoon.metF 0 b - Hoon.metF 0 a = d at h
  by_cases ht : b / 2 ^ d ≠ a
  · simp [ht] at h
  simp only [ht, if_false, Option.some.injEq] at h
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm] at h
  have hm : b % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have e := Nat.two_pow_add_eq_or_of_lt hm 1
  rw [Nat.mul_one] at e
  rw [← e] at h
  have := Nat.two_pow_pos d
  omega

/-- **(REQ-PRE)**: the prefix that `softRel` gives, the one `+soft-ask` records, is never 0 (the answers are
`[0 1]`, `[node d]` for an axis `d` that `+gep` gave, and `[(peg node y) 1]`). -/
theorem softRel_pre_ne {node pre x n' p' : Nat} (h : softRel node pre x = some (n', p')) : p' ≠ 0 := by
  unfold softRel at h
  by_cases h0 : node = 0
  · rw [if_pos h0] at h
    cases h
    decide
  · rw [if_neg h0] at h
    cases hg : gep x pre with
    | none => rw [hg] at h; cases h
    | some d =>
      rw [hg] at h
      cases d with
      | some d =>
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        have := gep_pos hg
        omega
      | none =>
        simp only [Option.bind_some] at h
        cases hg2 : gep pre x with
        | none => rw [hg2] at h; cases h
        | some y =>
          rw [hg2] at h
          cases y with
          | some y =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            omega
          | none =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            omega

/-- `+soft-rel` at the axis 1: the place itself, or "no part is the callee's". -/
theorem softRel_one {node pre node' pre' : Nat} (h : softRel node pre 1 = some (node', pre')) :
    (node = 0 ∧ node' = 0 ∧ pre' = 1) ∨ (node ≠ 0 ∧ node' = node ∧ pre' = pre) := by
  unfold softRel at h
  by_cases hn : node = 0
  · rw [if_pos hn] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨hn, h.1.symm, h.2.symm⟩
  · rw [if_neg hn] at h
    by_cases hp : pre = 0
    · subst hp; simp [gep] at h
    · rw [gep_one (by omega)] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨hn, h.1.symm, h.2.symm⟩

/-- Where no part of the noun is the callee's the prefix says nothing. -/
theorem softCut_zero (sur : NeedOrd) (k : Sock) (n : Need) (v : Noun) (pre : Nat) :
    softCut sur k n v 0 pre = softCut sur k n v 0 1 := by
  cases n <;> cases v <;> simp [softCut, softHalves]

/-- The cut at the place that `+soft-ask` records is the cut at the place of the label. -/
theorem softCut_rel (sur : NeedOrd) (k : Sock) (n : Need) (v : Noun) {node pre node' pre' : Nat}
    (h : softRel node pre 1 = some (node', pre')) :
    softCut sur k n v node' pre' = softCut sur k n v node pre := by
  rcases softRel_one h with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact (softCut_zero sur k n v pre).symm
  · rfl

/-! ## 4. The hooks of two states whose cuts are the same -/

theorem cutAll_append (sur : NeedOrd) (k : Sock) (A B : List Taken) :
    cutAll sur k (A ++ B) = (cutAll sur k A).bind fun x => (cutAll sur k B).map fun y =>
      ⟨x.own ++ y.own, x.tries ++ y.tries⟩ := by
  unfold cutAll
  rw [List.mapM_append]
  cases A.mapM (cutOne sur k) with
  | none => rfl
  | some a =>
    cases B.mapM (cutOne sur k) with
    | none => rfl
    | some b => simp

/-- The nouns taken apart on two sides: both stuck, or cuts that are the same. -/
def TakenR (cal : List Nat) (sur : NeedOrd) (k : Sock) : Option (List Taken) → Option (List Taken) → Prop
  | Option.none, Option.none => True
  | some ts, some ts' => CutR cal (cutAll sur k ts) (cutAll sur k ts')
  | _, _ => False

theorem TakenR.refl (cal : List Nat) (sur : NeedOrd) (k : Sock) (x : Option (List Taken)) : TakenR cal sur k x x := by
  cases x with
  | none => trivial
  | some ts => exact CutR.refl _ _

theorem TakenR.append {cal : List Nat} {sur : NeedOrd} {k : Sock} {X X' Y Y' : Option (List Taken)}
    (hx : TakenR cal sur k X X') (hy : TakenR cal sur k Y Y') :
    TakenR cal sur k (X.bind fun a => Y.map fun b => a ++ b) (X'.bind fun a => Y'.map fun b => a ++ b) := by
  cases X with
  | none =>
    cases X' with
    | none => trivial
    | some _ => exact hx.elim
  | some x =>
    cases X' with
    | none => exact hx.elim
    | some x' =>
      cases Y with
      | none =>
        cases Y' with
        | none => trivial
        | some _ => exact hy.elim
      | some y =>
        cases Y' with
        | none => exact hy.elim
        | some y' =>
          show CutR cal (cutAll sur k (x ++ y)) (cutAll sur k (x' ++ y'))
          rw [cutAll_append, cutAll_append]
          exact CutR.bind2 hx hy []

theorem fillOwnC_ownC (cal : List Nat) : ∀ (own : List (Nat × Noun)) (m : Regs),
    fillOwnC cal own m = fillOwnC cal (ownC cal own) m
  | [], _ => rfl
  | x :: rest, m => by
    by_cases hc : cal.contains x.1 = true
    · have e : ownC cal (x :: rest) = x :: ownC cal rest := by
        unfold ownC; rw [List.filter_cons]; simp only [hc, if_true]
      rw [e]
      show fillOwnC cal rest (if cal.contains x.1 then HoonMap.put m x.1 (some x.2) else m) =
        fillOwnC cal (ownC cal rest) (if cal.contains x.1 then HoonMap.put m x.1 (some x.2) else m)
      exact fillOwnC_ownC cal rest _
    · have e : ownC cal (x :: rest) = ownC cal rest := by
        unfold ownC; rw [List.filter_cons]; simp only [hc]; rfl
      rw [e]
      show fillOwnC cal rest (if cal.contains x.1 then HoonMap.put m x.1 (some x.2) else m) =
        fillOwnC cal (ownC cal rest) m
      rw [if_neg hc]
      exact fillOwnC_ownC cal rest m

/-- Below `N` the nouns that a cut gives are those that it gives to the registers below `N`.  (Since 2026-12-16
17:53 `fillOwn` gives a noun to every register of the cut; until then this was an equation of stores for the
registers of the callee's need.) -/
theorem fillOwn_ownC {N : Nat} : ∀ (own : List (Nat × Noun)) (m : Regs),
    Agree N (fillOwn own m) (fillOwn (ownC (List.range N) own) m)
  | [], m => Agree.refl N m
  | x :: rest, m => by
    by_cases hc : (List.range N).contains x.1 = true
    · have e : ownC (List.range N) (x :: rest) = x :: ownC (List.range N) rest := by
        unfold ownC; rw [List.filter_cons]; simp only [hc, if_true]
      rw [e]
      exact fillOwn_ownC rest _
    · have e : ownC (List.range N) (x :: rest) = ownC (List.range N) rest := by
        unfold ownC; rw [List.filter_cons]; simp only [hc]; rfl
      rw [e]
      have hx : N ≤ x.1 := by
        apply Nat.le_of_not_lt
        intro h
        exact hc (List.contains_iff_mem.2 (List.mem_range.2 h))
      show Agree N (fillOwn rest (HoonMap.put m x.1 (some x.2))) (fillOwn (ownC (List.range N) rest) m)
      exact (fillOwn_ownC rest _).trans
        (fillOwn_agree _ _ _ (Agree.put_right (Agree.refl N m) x.1 (some x.2) hx).symm)

/-- `fillOwn` leaves a register that is not in the cut as it was. -/
theorem fillOwn_get_out : ∀ (own : List (Nat × Noun)) (m : Regs) (x : Nat), (∀ y ∈ own, y.1 ≠ x) →
    HoonMap.get (fillOwn own m) x = HoonMap.get m x
  | [], _, _, _ => rfl
  | y :: own, m, x, h => by
    show HoonMap.get (fillOwn own (HoonMap.put m y.1 (some y.2))) x = _
    rw [fillOwn_get_out own _ x (fun z hz => h z (List.mem_cons_of_mem _ hz)), HoonMap.get_put,
      if_neg (fun e => h y (List.mem_cons_self ..) e.symm)]

/-- `fillTries` leaves a register that is in no need of a try as it was. -/
theorem fillTries_get_out : ∀ (tries : List (Nat × Noun × Need)) (m : Regs) (x : Nat),
    (∀ t ∈ tries, x ∉ flattenNeed t.2.2) → HoonMap.get (fillTries tries m) x = HoonMap.get m x
  | [], _, _, _ => rfl
  | t :: tries, m, x, h => by
    unfold fillTries
    simp only [List.foldl_cons]
    have ht := h t (List.mem_cons_self ..)
    have ih := fun m1 => fillTries_get_out tries m1 x (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    cases e1 : fillNeed whole t.2.2 t.2.1 m with
    | none => exact (ih _).trans (rests_get _ _ m x ht)
    | some a => exact (ih _).trans (fillNeed_get whole t.2.2 t.2.1 m a e1 x ht)

/-- The store that a cut fills is the store before at a register that no need of the nouns taken apart
names. -/
theorem cut_get_out {sur : NeedOrd} {k : Sock} {ts : List Taken} {c : Cut} (hc : cutAll sur k ts = some c)
    (m : Regs) (x : Nat) (hx : ∀ t ∈ ts, x ∉ flattenNeed t.ned) :
    HoonMap.get (fillTries c.tries (fillOwn c.own m)) x = HoonMap.get m x := by
  rw [fillTries_get_out _ _ x (fun t ht hm => by
    obtain ⟨tk, htk, hr⟩ := cutAll_regs hc t ht x hm
    exact hx tk htk hr)]
  exact fillOwn_get_out _ _ x (fun y hy e => by
    obtain ⟨tk, htk, hr⟩ := cutAll_own_regs hc y hy
    exact hx tk htk (e ▸ hr))

/-- **The hooks of two states respect stores that agree below `N`** at the block of the bond of a soft call that
both have, up to its recorded requests, when the nouns that the two take apart have the same cuts below `N`
(`TakenR (List.range N)`) and the cut of the second state keeps `P` (`hPf`; since 2026-12-16 17:53, when the
registers that `+sure-require-look` made for the looks of a record began to receive nouns: they are not below
`N`). -/
theorem softX_resp_cut {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e e' : SoftCall}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some e')
    (hkin : e'.kin = e.kin) (hb : e'.b = e.b) (hnd : e'.ned = e.ned) (hsu : e'.sur = e.sur) (hpr : e'.pro = e.pro)
    (hou : e'.out = e.out)
    (hT : ∀ a a', Agree N a a' → P a' →
      TakenR (List.range N) e.sur e.b.less (takenAt s rq o e a) (takenAt s' rq' o e' a'))
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → e.pro < N)
    (hPf : ∀ a' ts' c', takenAt s' rq' o e' a' = some ts' → cutAll e.sur e.b.less ts' = some c' → P a' →
      P (fillTries c'.tries (fillOwn c'.own a')))
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.Resp N P J (softX O scry s rq) (softX O scry s' rq') o := by
  constructor
  · intro a a' hA hPa
    simp only [softX, he, he', softFill, hnd, hsu, hb]
    have hT' := hT a a' hA hPa
    cases ht : takenAt s rq o e a with
    | none =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => trivial
      | some _ => rw [ht'] at hT'; exact hT'.elim
    | some ts =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => rw [ht'] at hT'; exact hT'.elim
      | some ts' =>
        rw [ht'] at hT'
        simp only [Option.map_some]
        have hT'' : CutR (List.range N) (cutAll e.sur e.b.less ts) (cutAll e.sur e.b.less ts') := hT'
        cases hc : cutAll e.sur e.b.less ts with
        | none =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => trivial
          | some _ => rw [hc'] at hT''; exact hT''.elim
        | some c =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => rw [hc'] at hT''; exact hT''.elim
          | some c' =>
            rw [hc'] at hT''
            obtain ⟨h1, h2⟩ := hT''
            simp only [Option.map_some]
            show Agree N _ (fillTries c'.tries (fillOwn c'.own a')) ∧ P _
            refine ⟨?_, hPf a' ts' c' ht' hc' hPa⟩
            rw [h1]
            refine fillTries_agree _ _ _ ?_
            have e1 := fillOwn_ownC (N := N) c.own a
            have e2 := fillOwn_ownC (N := N) c'.own a'
            rw [h2] at e2
            exact (e1.trans (fillOwn_agree _ _ _ hA)).trans e2.symm
  · intro st tr a a' hA hPa
    simp only [softX, he, he', softJump, softKno_congr hkin hb, hnd, hsu, hb, hkin, hpr, hou]
    have hT' := hT a a' hA hPa
    cases ht : takenAt s rq o e a with
    | none =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => trivial
      | some _ => rw [ht'] at hT'; exact hT'.elim
    | some ts =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => rw [ht'] at hT'; exact hT'.elim
      | some ts' =>
        rw [ht'] at hT'
        simp only [Option.bind_some]
        have hT'' : CutR (List.range N) (cutAll e.sur e.b.less ts) (cutAll e.sur e.b.less ts') := hT'
        cases hc : cutAll e.sur e.b.less ts with
        | none =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => trivial
          | some _ => rw [hc'] at hT''; exact hT''.elim
        | some c =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => rw [hc'] at hT''; exact hT''.elim
          | some c' =>
            rw [hc'] at hT''
            obtain ⟨h1, _⟩ := hT''
            simp only [Option.bind_some]
            rw [h1]
            split
            · trivial
            · rw [subjectOf_agree hA _ e.ned 1 (softKno e) hned]
              cases hS : subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) a e.ned 1 (softKno e) with
              | none => trivial
              | some S =>
                simp only [Option.bind_some]
                by_cases hk1 : e.kin = 1
                · simp only [if_pos hk1]
                  cases O.call st e.b true [S] tr scry with
                  | none => trivial
                  | some r => exact rfl
                · simp only [if_neg hk1]
                  by_cases hk0 : e.kin = 0
                  · simp only [if_pos hk0]
                    cases O.call st e.b true [S] tr scry with
                    | none => trivial
                    | some r =>
                      simp only [Option.bind_some]
                      rcases (afterCall_agree hA r.2 tr (hpro hk0) r.1).cases with
                        ⟨g1, g2⟩ | ⟨t, b, b', tr1, st1, g1, g2, hB, hV, hV'⟩
                      · rw [g1, g2]; trivial
                      · rw [g1, g2]
                        simp only [Option.map_some]
                        cases t with
                        | zero v => exact ⟨rfl, rfl, rfl, ⟨hB, hP _ _ hPa hV'⟩, hJ hk1⟩
                        | one v => exact rfl
                        | two v => exact rfl
                  · simp only [if_neg hk0]
                    by_cases hk2 : e.kin = 2
                    · simp only [if_pos hk2]
                      exact ⟨rfl, rfl, rfl, ⟨hA, hPa⟩, hJ hk1⟩
                    · simp only [if_neg hk2]; trivial

end Formalization.SkaModel.RunSpec
