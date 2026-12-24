import lemmas.RunS.RunMedeSoft
import lemmas.RunS.RunShapeLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE): the halves of a place, and the records of `+mede` (track RN1, thirty-third run, Fable 5.2,
2026-12-21)

`+soft-cut`, `+soft-split` and the loop of `+mede` go down a cell by the halves of its place
(`descend (node, pre) i`).  The halves of a need of (ENT-SHAPE) are of (ENT-SHAPE) at the halves of the place
(`ShapeE.halves`, `ShapeE.halves_leaf`), so (ENT-SHAPE) with "no `%lax`" is kept by the halves
(`halvesClosed_shape`), and the records that the gate of `+mede` makes at a soft label are of the shape when the
need of the entry is (`medeRec_shape`). -/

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

/-- (ENT-SHAPE) with "no `%lax`" is kept by the halves of a cell. -/
theorem halvesClosed_shape (cn : Need) : HalvesClosed (fun nd n pr => ShapeE cn nd n pr ∧ noLax n = true) := by
  intro nd pr h t e he hs
  obtain ⟨a, b⟩ := hs.1.halves he
  have hl : noLax h = true ∧ noLax t = true := by
    have := hs.2
    rcases he with rfl | ⟨r, rfl⟩ <;> simpa [noLax] using this
  exact ⟨⟨a, hl.1⟩, ⟨b, hl.2⟩⟩

/-- **The records of the gate of `+mede` at a soft label are of (ENT-SHAPE) and hold no `%lax`** when the need
of the entry is and does: with the clause of `medeGate_soft`. -/
theorem medeRec_shape (cn : Need) {su : Sure LS} {sp : SoftPart} {g g1 : Gen TM} {ned' : Need} {R : List Rec}
    (h3 : sureRequireLook su g = some ((ned', []), g1)) (hl : softLook sp su.lok = some true)
    (F : ∀ Sh : Nat → Need → Nat → Prop, HalvesClosed Sh → (sp.node = 0 → Sh 0 ned' 1) →
      (sp.node ≠ 0 → Sh sp.node ned' sp.pre) → ∀ z ∈ R, Sh z.2.2.1 z.2.1 z.2.2.2)
    (hs : ShapeE cn sp.node su.ned sp.pre ∧ noLax su.ned = true) :
    ∀ z ∈ R, ShapeE cn z.2.2.1 z.2.1 z.2.2.2 ∧ noLax z.2.1 = true := by
  obtain ⟨a, b⟩ := sureRequireLook_shape cn su g g1 ned' h3 sp hl hs.1
  have hn : noLax ned' = true := b.trans hs.2
  exact F _ (halvesClosed_shape cn) (fun _ => ⟨ShapeE.zero _ _ _, hn⟩) (fun _ => ⟨a, hn⟩)

end Formalization.SkaModel.RunSpec
