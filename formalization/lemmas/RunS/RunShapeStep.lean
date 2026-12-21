import lemmas.RunS.RunSoftGate

/-! # (ENT-SHAPE): the halves (track RN1, thirty-third run, Fable 5.2, 2026-12-21)

`+soft-split` hands the halves of the need of an entry on at the parts `descend (node, pre) i` (`softMake_half`
of `RunSoftGate.lean`), the halves being those of `+split-need` (`SplitN`): a half of a `%both` goes through
`+must`, which decorates its top.  `sure-loop` of `+coerce-lazy` and `+soft-cut` go down the same way.  The
halves of a need of (ENT-SHAPE) are of (ENT-SHAPE) (`ShapeE.split`), so the pieces that `+soft-split` makes
meet `ShapeTr` (`softSplit_shape`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The parts of the halves of a cell at a node that is no 0, when the cell is not handed on whole. -/
theorem halves_one {a : Nat} (ha : a ≠ 0) :
    (softHalves a 1).getD ((0, 1), (0, 1)) = ((2 * a, 1), (2 * a + 1, 1)) := by
  have e2 : Hoon.pegF a 2 = 2 * a := by rw [zpeg_eq]; simp; omega
  have e3 : Hoon.pegF a 3 = 2 * a + 1 := by rw [zpeg_eq]; simp; omega
  simp [softHalves, ha, e2, e3]

/-- The halves of a cell whose part has a prefix. -/
theorem halves_pre {node pre : Nat} (hn : node ≠ 0) (h0 : pre ≠ 0) (h1 : pre ≠ 1) :
    (softHalves node pre).getD ((0, 1), (0, 1)) =
      if cap pre = 2 then ((node, mas pre), (0, 1)) else ((0, 1), (node, mas pre)) := by
  simp only [softHalves, if_neg hn, if_neg h1, if_neg h0]
  split <;> rfl

theorem halves_zero {node : Nat} (hn : node ≠ 0) : (softHalves node 0).getD ((0, 1), (0, 1)) = ((0, 1), (0, 1)) := by
  simp [softHalves, hn]

theorem RootR.trans {a b c : Need} (h1 : RootR a b) (h2 : RootR b c) : RootR a c := by
  rcases h1 with rfl | ⟨rfl, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨e, _⟩ | ⟨h, t, r', e, _⟩
    · exact Or.inr (Or.inl ⟨rfl, r, rfl⟩)
    · cases e
    · cases e
  · rcases h2 with rfl | ⟨e, _⟩ | ⟨h', t', r', e, _⟩
    · exact Or.inr (Or.inr ⟨h, t, r, rfl, rfl⟩)
    · cases e
    · cases e

theorem MustN.root {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) : RootR h nh := by
  cases M with
  | both _ _ _ => exact Or.inl rfl
  | this _ => exact Or.inl rfl
  | pair p q r _ => exact Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)
  | none r _ => exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)

theorem ShapeAt.self (n : Need) (a : Nat) : ShapeAt n a a n := by
  cases n <;> (rw [ShapeAt]; exact Or.inl ⟨rfl, RootR.refl _⟩)

/-- A need with its top decorated is of the shape too. -/
theorem ShapeAt.root : ∀ (cn : Need) (a node : Nat) (e e' : Need), ShapeAt cn a node e → RootR e e' →
    ShapeAt cn a node e'
  | Need.pair h t, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, Or.inl ⟨hu, ShapeAt.root h _ _ _ _ h1 hr⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨hu, ShapeAt.root t _ _ _ _ h1 hr⟩⟩
  | Need.both r h t, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, Or.inl ⟨hu, ShapeAt.root h _ _ _ _ h1 hr⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨hu, ShapeAt.root t _ _ _ _ h1 hr⟩⟩
  | Need.none, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, h2⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, h2.trans hr⟩
  | Need.this r, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, h2⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, h2.trans hr⟩
  | Need.lax g r h t, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, h2⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, h2.trans hr⟩

/-- Below a node where the need is a leaf (`%none`, `%this`) the callee needs nothing. -/
theorem ShapeAt.below : ∀ (cn : Need) (a node : Nat) (e : Need), 1 ≤ a → under a node → ShapeAt cn a node e →
    (e = Need.none ∨ ∃ r, e = Need.this r) → ∀ (node' : Nat) (e' : Need), under node node' → node' ≠ node →
    RootR Need.none e' → ShapeAt cn a node' e'
  | Need.pair h t, a, node, e, ha, hua, hs, hleaf, node', e', hu, hne, hr => by
    rw [ShapeAt] at hs ⊢
    have hle := under_le hu
    rcases hs with ⟨_, h2⟩ | ⟨hna, ⟨hu2, h1⟩ | ⟨hu2, h1⟩⟩
    · rcases h2 with e1 | ⟨e1, _⟩ | ⟨_, _, r', _, e2⟩
      · rcases hleaf with rfl | ⟨r, rfl⟩ <;> cases e1
      · cases e1
      · rcases hleaf with rfl | ⟨r, rfl⟩ <;> cases e2
    · have := under_le hu2
      exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu2 hu,
        ShapeAt.below h _ _ _ (by omega) hu2 h1 hleaf _ _ hu hne hr⟩⟩
    · have := under_le hu2
      exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu2 hu,
        ShapeAt.below t _ _ _ (by omega) hu2 h1 hleaf _ _ hu hne hr⟩⟩
  | Need.both r h t, a, node, e, ha, hua, hs, hleaf, node', e', hu, hne, hr => by
    rw [ShapeAt] at hs ⊢
    have hle := under_le hu
    rcases hs with ⟨_, h2⟩ | ⟨hna, ⟨hu2, h1⟩ | ⟨hu2, h1⟩⟩
    · rcases h2 with e1 | ⟨e1, _⟩ | ⟨_, _, r', e1, _⟩
      · rcases hleaf with rfl | ⟨r, rfl⟩ <;> cases e1
      · cases e1
      · cases e1
    · have := under_le hu2
      exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu2 hu,
        ShapeAt.below h _ _ _ (by omega) hu2 h1 hleaf _ _ hu hne hr⟩⟩
    · have := under_le hu2
      exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu2 hu,
        ShapeAt.below t _ _ _ (by omega) hu2 h1 hleaf _ _ hu hne hr⟩⟩
  | Need.none, a, node, e, ha, hua, hs, hleaf, node', e', hu, hne, hr => by
    rw [ShapeAt]
    have h1 := under_le hu
    have h2 := under_le hua
    exact Or.inr ⟨by omega, hr⟩
  | Need.this r, a, node, e, ha, hua, hs, hleaf, node', e', hu, hne, hr => by
    rw [ShapeAt]
    have h1 := under_le hu
    have h2 := under_le hua
    exact Or.inr ⟨by omega, hr⟩
  | Need.lax g r h t, a, node, e, ha, hua, hs, hleaf, node', e', hu, hne, hr => by
    rw [ShapeAt]
    have h1 := under_le hu
    have h2 := under_le hua
    exact Or.inr ⟨by omega, hr⟩

/-- The halves of a cell of the shape, at the two nodes below. -/
theorem ShapeAt.kids : ∀ (cn : Need) (a node : Nat) (e h t : Need), 1 ≤ a → under a node → ShapeAt cn a node e →
    (e = Need.pair h t ∨ ∃ r, e = Need.both r h t) →
    ShapeAt cn a (2 * node) h ∧ ShapeAt cn a (2 * node + 1) t
  | Need.pair hn tn, a, node, e, h, t, ha, hua, hs, he => by
    rw [ShapeAt] at hs
    have h2 := under_le hua
    rcases hs with ⟨rfl, hr⟩ | ⟨hna, ⟨hu2, h1⟩ | ⟨hu2, h1⟩⟩
    · have hk : h = hn ∧ t = tn := by
        rcases hr with e1 | ⟨e1, _⟩ | ⟨h', t', r', e1, e2⟩
        · subst e1
          rcases he with e3 | ⟨r, e3⟩
          · cases e3; exact ⟨rfl, rfl⟩
          · cases e3
        · cases e1
        · cases e1
          subst e2
          rcases he with e3 | ⟨r, e3⟩
          · cases e3
          · cases e3; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hk
      constructor
      · rw [ShapeAt]; exact Or.inr ⟨by omega, Or.inl ⟨under_refl _, ShapeAt.self h _⟩⟩
      · rw [ShapeAt]; exact Or.inr ⟨by omega, Or.inr ⟨under_refl _, ShapeAt.self t _⟩⟩
    · have h3 := under_le hu2
      obtain ⟨k1, k2⟩ := ShapeAt.kids hn (2 * a) node e h t (by omega) hu2 h1 he
      constructor
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu2 (under_child (by omega) (i := 0) (by omega)), k1⟩⟩
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu2 (under_child (by omega) (i := 1) (by omega)), k2⟩⟩
    · have h3 := under_le hu2
      obtain ⟨k1, k2⟩ := ShapeAt.kids tn (2 * a + 1) node e h t (by omega) hu2 h1 he
      constructor
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu2 (under_child (by omega) (i := 0) (by omega)), k1⟩⟩
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu2 (under_child (by omega) (i := 1) (by omega)), k2⟩⟩
  | Need.both rn hn tn, a, node, e, h, t, ha, hua, hs, he => by
    rw [ShapeAt] at hs
    have h2 := under_le hua
    rcases hs with ⟨rfl, hr⟩ | ⟨hna, ⟨hu2, h1⟩ | ⟨hu2, h1⟩⟩
    · have hk : h = hn ∧ t = tn := by
        rcases hr with e1 | ⟨e1, _⟩ | ⟨h', t', r', e1, e2⟩
        · subst e1
          rcases he with e3 | ⟨r, e3⟩
          · cases e3
          · cases e3; exact ⟨rfl, rfl⟩
        · cases e1
        · cases e1
      obtain ⟨rfl, rfl⟩ := hk
      constructor
      · rw [ShapeAt]; exact Or.inr ⟨by omega, Or.inl ⟨under_refl _, ShapeAt.self h _⟩⟩
      · rw [ShapeAt]; exact Or.inr ⟨by omega, Or.inr ⟨under_refl _, ShapeAt.self t _⟩⟩
    · have h3 := under_le hu2
      obtain ⟨k1, k2⟩ := ShapeAt.kids hn (2 * a) node e h t (by omega) hu2 h1 he
      constructor
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu2 (under_child (by omega) (i := 0) (by omega)), k1⟩⟩
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu2 (under_child (by omega) (i := 1) (by omega)), k2⟩⟩
    · have h3 := under_le hu2
      obtain ⟨k1, k2⟩ := ShapeAt.kids tn (2 * a + 1) node e h t (by omega) hu2 h1 he
      constructor
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu2 (under_child (by omega) (i := 0) (by omega)), k1⟩⟩
      · rw [ShapeAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu2 (under_child (by omega) (i := 1) (by omega)), k2⟩⟩
  | Need.none, a, node, e, h, t, ha, hua, hs, he => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;>
    · rcases hr with e1 | ⟨_, r', e1⟩ | ⟨_, _, _, e1, _⟩
      · subst e1; rcases he with e3 | ⟨r, e3⟩ <;> cases e3
      · subst e1; rcases he with e3 | ⟨r, e3⟩ <;> cases e3
      · cases e1
  | Need.this rn, a, node, e, h, t, ha, hua, hs, he => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;>
    · rcases hr with e1 | ⟨e0, r', e1⟩ | ⟨_, _, _, e1, _⟩
      · subst e1; rcases he with e3 | ⟨r, e3⟩ <;> cases e3
      · subst e1; rcases he with e3 | ⟨r, e3⟩ <;> cases e3
      · cases e1
  | Need.lax g rn hn tn, a, node, e, h, t, ha, hua, hs, he => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;>
    · rcases hr with e1 | ⟨e0, r', e1⟩ | ⟨_, _, _, e1, _⟩
      · subst e1; rcases he with e3 | ⟨r, e3⟩ <;> cases e3
      · subst e1; rcases he with e3 | ⟨r, e3⟩ <;> cases e3
      · cases e1

theorem under_one_of {b : Nat} (hb : 1 ≤ b) : under 1 b := ⟨b, hb, (zpeg_left b hb).symm⟩

theorem ShapeE.of_at {cn : Need} {node : Nat} {e : Need} (hs : ShapeAt cn 1 node e) : ShapeE cn node e 1 := by
  cases e with
  | pair h t => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))
  | both r h t => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))
  | none => rw [ShapeE]; exact Or.inr (Or.inr hs)
  | this r => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))
  | lax g r h t => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))

/-- Where the callee needs nothing at the node, a `%this` or nothing is of the shape at every prefix. -/
theorem ShapeE.leaf {cn : Need} {node : Nat} {e0 : Need} (hs : ShapeAt cn 1 node Need.none)
    (hr : RootR Need.none e0) (pre : Nat) : ShapeE cn node e0 pre := by
  rcases hr with rfl | ⟨_, r, rfl⟩ | ⟨_, _, _, e1, _⟩
  · rw [ShapeE]; exact Or.inr (Or.inr hs)
  · rw [ShapeE]
    by_cases h1 : pre = 1
    · exact Or.inr (Or.inr (Or.inl ⟨h1, ShapeAt.root _ _ _ _ _ hs (Or.inr (Or.inl ⟨rfl, r, rfl⟩))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hs⟩))
  · cases e1

/-- **A need of (ENT-SHAPE) with its top decorated is of (ENT-SHAPE)** (`+must`, `+sure-require-look` at the
top). -/
theorem ShapeE.root {cn : Need} {node : Nat} {e e' : Need} {pre : Nat} (hs : ShapeE cn node e pre)
    (hr : RootR e e') : ShapeE cn node e' pre := by
  rcases hr with rfl | ⟨rfl, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact hs
  · rw [ShapeE] at hs
    rcases hs with h0 | h0 | hs
    · rw [ShapeE]; exact Or.inl h0
    · rw [ShapeE]; exact Or.inr (Or.inl h0)
    · exact ShapeE.leaf hs (Or.inr (Or.inl ⟨rfl, r, rfl⟩)) pre
  · rw [ShapeE] at hs
    rw [ShapeE]
    rcases hs with h0 | h0 | ⟨h1, hs⟩ | hs
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, ShapeAt.root _ _ _ _ _ hs (Or.inr (Or.inr ⟨h, t, r, rfl, rfl⟩))⟩))
    · exact Or.inr (Or.inr (Or.inr hs))

theorem descend_pre0 {node : Nat} (hn : node ≠ 0) (i : Nat) : descend (node, 0) i = (0, 1) := by
  unfold descend
  simp only [halves_zero hn]
  split <;> rfl

theorem descend_pre {node pre : Nat} (hn : node ≠ 0) (h0 : pre ≠ 0) (h1 : pre ≠ 1) :
    descend (node, pre) 0 = (if cap pre = 2 then (node, mas pre) else (0, 1)) ∧
    descend (node, pre) 1 = (if cap pre = 2 then (0, 1) else (node, mas pre)) := by
  unfold descend
  simp only [halves_pre hn h0 h1]
  by_cases hc : cap pre = 2 <;> simp [hc]

theorem descend_one' {node : Nat} (hn : node ≠ 0) :
    descend (node, 1) 0 = (2 * node, 1) ∧ descend (node, 1) 1 = (2 * node + 1, 1) := by
  unfold descend
  simp only [halves_one hn]
  simp

/-- **The halves of a cell of (ENT-SHAPE)** are of (ENT-SHAPE) at the parts below. -/
theorem ShapeE.halves {cn : Need} {node : Nat} {e h t : Need} {pre : Nat} (hs : ShapeE cn node e pre)
    (he : e = Need.pair h t ∨ ∃ r, e = Need.both r h t) :
    ShapeE cn (descend (node, pre) 0).1 h (descend (node, pre) 0).2 ∧
    ShapeE cn (descend (node, pre) 1).1 t (descend (node, pre) 1).2 := by
  by_cases hn : node = 0
  · subst hn; rw [descend_zero, descend_zero]; exact ⟨ShapeE.zero _ _ _, ShapeE.zero _ _ _⟩
  have key : node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node e) ∨
      (pre ≠ 1 ∧ ((cap pre = 2 ∧ ShapeE cn node h (mas pre)) ∨ (cap pre ≠ 2 ∧ ShapeE cn node t (mas pre)))) := by
    rcases he with rfl | ⟨r, rfl⟩ <;> (rw [ShapeE] at hs; exact hs)
  rcases key with h0 | rfl | ⟨rfl, hs'⟩ | ⟨h1, hs'⟩
  · exact absurd h0 hn
  · rw [descend_pre0 hn, descend_pre0 hn]; exact ⟨ShapeE.zero _ _ _, ShapeE.zero _ _ _⟩
  · obtain ⟨d0, d1⟩ := descend_one' hn
    rw [d0, d1]
    obtain ⟨k1, k2⟩ := ShapeAt.kids cn 1 node e h t (Nat.le_refl 1) (under_one_of (by omega)) hs' he
    exact ⟨ShapeE.of_at k1, ShapeE.of_at k2⟩
  · by_cases h0 : pre = 0
    · subst h0; rw [descend_pre0 hn, descend_pre0 hn]; exact ⟨ShapeE.zero _ _ _, ShapeE.zero _ _ _⟩
    obtain ⟨d0, d1⟩ := descend_pre hn h0 h1
    rw [d0, d1]
    rcases hs' with ⟨hc, hs'⟩ | ⟨hc, hs'⟩
    · rw [if_pos hc, if_pos hc]; exact ⟨hs', ShapeE.zero _ _ _⟩
    · rw [if_neg hc, if_neg hc]; exact ⟨ShapeE.zero _ _ _, hs'⟩

/-- **The halves of a leaf of (ENT-SHAPE)** (a split register, or nothing): a `%this` or nothing at the parts
below. -/
theorem ShapeE.halves_leaf {cn : Need} {node : Nat} {e : Need} {pre : Nat} (hs : ShapeE cn node e pre)
    (he : e = Need.none ∨ ∃ r, e = Need.this r) (e0 e1 : Need) (r0 : RootR Need.none e0)
    (r1 : RootR Need.none e1) :
    ShapeE cn (descend (node, pre) 0).1 e0 (descend (node, pre) 0).2 ∧
    ShapeE cn (descend (node, pre) 1).1 e1 (descend (node, pre) 1).2 := by
  by_cases hn : node = 0
  · subst hn; rw [descend_zero, descend_zero]; exact ⟨ShapeE.zero _ _ _, ShapeE.zero _ _ _⟩
  by_cases h0 : pre = 0
  · subst h0; rw [descend_pre0 hn, descend_pre0 hn]; exact ⟨ShapeE.zero _ _ _, ShapeE.zero _ _ _⟩
  have key : (pre = 1 ∧ ShapeAt cn 1 node e) ∨ (pre ≠ 1 ∧ ShapeAt cn 1 node Need.none) := by
    rcases he with rfl | ⟨r, rfl⟩
    · rw [ShapeE] at hs
      rcases hs with h | h | h
      · exact absurd h hn
      · exact absurd h h0
      · by_cases h1 : pre = 1
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩
    · rw [ShapeE] at hs
      rcases hs with h | h | h | h
      · exact absurd h hn
      · exact absurd h h0
      · exact Or.inl h
      · exact Or.inr h
  rcases key with ⟨rfl, hs'⟩ | ⟨h1, hs'⟩
  · obtain ⟨d0, d1⟩ := descend_one' hn
    rw [d0, d1]
    have hu := under_one_of (b := node) (by omega)
    exact ⟨ShapeE.of_at (ShapeAt.below cn 1 node e (Nat.le_refl 1) hu hs' he _ _
        (under_child (by omega) (i := 0) (by omega)) (by omega) r0),
      ShapeE.of_at (ShapeAt.below cn 1 node e (Nat.le_refl 1) hu hs' he _ _
        (under_child (by omega) (i := 1) (by omega)) (by omega) r1)⟩
  · obtain ⟨d0, d1⟩ := descend_pre hn h0 h1
    rw [d0, d1]
    by_cases hc : cap pre = 2
    · rw [if_pos hc, if_pos hc]; exact ⟨ShapeE.leaf hs' r0 _, ShapeE.zero _ _ _⟩
    · rw [if_neg hc, if_neg hc]; exact ⟨ShapeE.zero _ _ _, ShapeE.leaf hs' r1 _⟩

/-- **The halves that `+split-need` gives of a need of (ENT-SHAPE)** (`SplitN` of `RunSoftGate.lean`) are of
(ENT-SHAPE) at the parts `descend (node, pre) i` that `+soft-split` names them at. -/
theorem ShapeE.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hs : ShapeE cn node e pre) (S : SplitN N e nh nt K) :
    ShapeE cn (descend (node, pre) 0).1 nh (descend (node, pre) 0).2 ∧
    ShapeE cn (descend (node, pre) 1).1 nt (descend (node, pre) 1).2 := by
  cases S with
  | pair p q => exact hs.halves (Or.inl rfl)
  | none => exact hs.halves_leaf (Or.inl rfl) _ _ (RootR.refl _) (RootR.refl _)
  | this r h t _ _ _ =>
    exact hs.halves_leaf (Or.inr ⟨r, rfl⟩) _ _ (Or.inr (Or.inl ⟨rfl, h, rfl⟩)) (Or.inr (Or.inl ⟨rfl, t, rfl⟩))
  | both r h t hr tr nh nt M1 M2 =>
    obtain ⟨a, b⟩ := hs.halves (Or.inr ⟨r, rfl⟩)
    exact ⟨a.root M1.root, b.root M2.root⟩

/-- **The pieces of `+soft-split`** (Hoon line 5356) meet `ShapeTr`: the need of a piece is the half of the
need of the entry, at the half of the part of its label. -/
theorem softSplit_shape {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q →
      ShapeTr p e.sure.ned q b.sure.ned := by
  obtain ⟨p1, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, S, _⟩ := softSplit_gate h hd hnl hnd hreg
  intro p hp b hb q hq cn hs
  rw [hg] at hp; cases hp
  obtain ⟨_, _, _, _, c3⟩ := mkPiece_st e3
  obtain ⟨_, _, _, f4, c4⟩ := mkPiece_st e4
  obtain ⟨S0, S1⟩ := ShapeE.split hs S
  rcases List.mem_append.1 hb with hb | hb
  · rcases c3 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have h4 := f4 g1.bo (by rw [eb]; show g1.bo ≠ g1.bo + 1; omega)
      have hq' : HoonMap.get s'.sofp g1.bo = some q := hq
      rw [h4] at hq'
      have ec' : HoonMap.get s3.sofp g1.bo = some ⟨p1.o, (descend (p1.node, p1.pre) 0).1,
          (descend (p1.node, p1.pre) 0).2⟩ := ec
      rw [ec'] at hq'; cases hq'
      exact S0
  · rcases c4 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have hq' : HoonMap.get s'.sofp s3.g.bo = some q := hq
      rw [ec] at hq'; cases hq'
      exact S1

end Formalization.SkaModel.RunSpec
