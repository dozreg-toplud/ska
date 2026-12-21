import lemmas.RunS.RunShapeInto
import lemmas.RunS.RunEntDef
import lemmas.RunS.RunInto

/-!
# The clauses of an entry at a soft label across `+soft-split` and `+soft-into` (track RN1, Fable 5.2, runs
thirty-three and thirty-four, 2026-12-21)

The theory of `EntR` (`RunEntDef.lean`: (ENT-SHAPE) with (ENT-REG) and (ENT-PATH) / (ENT-OFF)) that the gate specs
of `+soft-split` and `+soft-into` need, upstream of `RunSplitSoft.lean` and `RunIntoSoft.lean`, so that the
specs can hand `EntTr` to the rule `part` of the class of entries (`EntClass0` of `RunNext.lean`).  The text was
written in the thirty-third run in `RunBondPos.lean`, `RunBondSplit.lean` and `RunBondEnt.lean` and is moved
here unchanged in the thirty-fourth (import order only):

* the walks by position in the callee's need: `BelowAt` (strictly below the top of the part at a node), `TopAt`
  (the register at the top of the part), with their algebra (`BelowAt.up`, `TopAt.below_strict`,
  `RegAt.below_comp`, `ShapeAt.regAt`, `ShapeAt.below_inner`, `ShapeAt.topAt_half`, `ShapeAt.decor`);
* `EntR.split`, **`softSplit_entR`**, `softSplit_entTr`: both pieces of `+soft-split` meet the three clauses;
* `IntoN.wayEntR`, `IntoN.sibEntR`, **`softInto_entR`**, `softInto_entTr`: every piece of `+soft-into` does.

The part of `+soft-from` (`entR_from`) is in `RunZero.lean`; the state clause (BOND-POS) and its gates are in
`RunBondPos.lean`, `RunBondSplit.lean`, `RunBondWalk.lean`, `RunBondEnt.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **The register `x` stands strictly below the top of the part of the callee's need at the node `node`**,
walked from the axis `a` where the callee's need is `cn` (the walk of `ShapeAt`). -/
def BelowAt : Need → Nat → Nat → Nat → Prop
  | Need.pair h t, a, node, x => (node = a ∧ x ∈ innerRegs (Need.pair h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ BelowAt h (2 * a) node x) ∨
        (under (2 * a + 1) node ∧ BelowAt t (2 * a + 1) node x)))
  | Need.both r h t, a, node, x => (node = a ∧ x ∈ innerRegs (Need.both r h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ BelowAt h (2 * a) node x) ∨
        (under (2 * a + 1) node ∧ BelowAt t (2 * a + 1) node x)))
  | Need.none, _, _, _ => False
  | Need.this _, _, _, _ => False
  | Need.lax g r h t, a, node, x => node = a ∧ x ∈ innerRegs (Need.lax g r h t)

/-- A register strictly below the top of a need that is a need with its top decorated is strictly below the
top of that need. -/
theorem RootR.innerR {n e : Need} (h : RootR n e) : ∀ x ∈ innerRegs e, x ∈ innerRegs n := by
  rcases h with rfl | ⟨_, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact fun x hx => hx
  · intro x hx; cases hx
  · intro x hx; exact hx

/-- A register strictly below the top of a need of (ENT-SHAPE) at a node stands strictly below the top of the
callee's need at the node. -/
theorem ShapeAt.belowAt : ∀ (cn : Need) (a node : Nat) (e : Need), ShapeAt cn a node e →
    ∀ x ∈ innerRegs e, BelowAt cn a node x
  | Need.pair h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs; rw [BelowAt]
    rcases hs with ⟨ha, hr⟩ | ⟨ha, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨ha, hr.innerR x hx⟩
    · exact Or.inr ⟨ha, Or.inl ⟨hu, ShapeAt.belowAt h _ _ _ h1 x hx⟩⟩
    · exact Or.inr ⟨ha, Or.inr ⟨hu, ShapeAt.belowAt t _ _ _ h1 x hx⟩⟩
  | Need.both r h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs; rw [BelowAt]
    rcases hs with ⟨ha, hr⟩ | ⟨ha, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨ha, hr.innerR x hx⟩
    · exact Or.inr ⟨ha, Or.inl ⟨hu, ShapeAt.belowAt h _ _ _ h1 x hx⟩⟩
    · exact Or.inr ⟨ha, Or.inr ⟨hu, ShapeAt.belowAt t _ _ _ h1 x hx⟩⟩
  | Need.none, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> cases hr.innerR x hx
  | Need.this r, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> cases hr.innerR x hx
  | Need.lax g r h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs; rw [BelowAt]
    rcases hs with ⟨ha, hr⟩ | ⟨_, hr⟩
    · exact ⟨ha, hr.innerR x hx⟩
    · cases hr.innerR x hx

/-! ## The algebra of `BelowAt` that a gate needs (pure facts of a need; used by no law yet) -/

/-- A register strictly below the top of a part is strictly below the top of the need. -/
theorem BelowAt.inner : ∀ (cn : Need) (a node y : Nat), BelowAt cn a node y → y ∈ innerRegs cn
  | Need.pair h t, a, node, y, hb => by
    rw [BelowAt] at hb
    rcases hb with ⟨_, hy⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact hy
    · exact List.mem_append_left _ (inner_sub h y (BelowAt.inner h _ _ _ h1))
    · exact List.mem_append_right _ (inner_sub t y (BelowAt.inner t _ _ _ h1))
  | Need.both r h t, a, node, y, hb => by
    rw [BelowAt] at hb
    rcases hb with ⟨_, hy⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact hy
    · exact List.mem_append_left _ (inner_sub h y (BelowAt.inner h _ _ _ h1))
    · exact List.mem_append_right _ (inner_sub t y (BelowAt.inner t _ _ _ h1))
  | Need.none, a, node, y, hb => by rw [BelowAt] at hb; cases hb
  | Need.this r, a, node, y, hb => by rw [BelowAt] at hb; cases hb
  | Need.lax g r h t, a, node, y, hb => by rw [BelowAt] at hb; exact hb.2

/-- No register that the callee's need does not name stands below the top of a part of it. -/
theorem not_belowAt_of_not_mem {cn : Need} {a node y : Nat} (h : y ∉ flattenNeed cn) : ¬ BelowAt cn a node y :=
  fun hb => h (inner_sub cn y (BelowAt.inner cn a node y hb))

/-- A part strictly under the axis `a` is at or under `2 * a`. -/
theorem under_twice_le {a n : Nat} (ha : 1 ≤ a) (hu : under a n) (hn : n ≠ a) : 2 * a ≤ n := by
  rcases (under_iff ha n).1 hu with h | ⟨_, h⟩
  · exact absurd h hn
  · have := under_le h; omega

theorem not_under_sib {a : Nat} (ha : 1 ≤ a) : ¬ under (2 * a) (2 * a + 1) := fun h => by
  rcases (under_iff (by omega : 1 ≤ 2 * a) (2 * a + 1)).1 h with h | ⟨_, h⟩
  · omega
  · have := under_le h; omega

/-- **`BelowAt` goes up**: a register strictly below the top of the part at a node `m` is strictly below the
top of the part at every node `n` that holds `m`. -/
theorem BelowAt.up : ∀ (cn : Need) (a n m y : Nat), 1 ≤ a → under a n → under n m → BelowAt cn a m y →
    BelowAt cn a n y
  | Need.pair h t, a, n, m, y, ha, hn, hm, hb => by
    rw [BelowAt] at hb ⊢
    by_cases e : n = a
    · refine Or.inl ⟨e, ?_⟩
      rcases hb with ⟨_, hy⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
      · exact hy
      · exact List.mem_append_left _ (inner_sub h y (BelowAt.inner h _ _ _ h1))
      · exact List.mem_append_right _ (inner_sub t y (BelowAt.inner t _ _ _ h1))
    · have h2 := under_twice_le ha hn e
      rcases hb with ⟨e', _⟩ | ⟨_, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
      · subst e'; have := under_le hm; have := under_le hn; omega
      · have hun : under (2 * a) n := by
          rcases under_comp (by omega) (by omega) m hu hm with h' | h'
          · exact h'
          · have := under_le h'
            have e2 : n = 2 * a := by omega
            rw [e2]; exact under_refl _
        exact Or.inr ⟨e, Or.inl ⟨hun, BelowAt.up h _ _ _ _ (by omega) hun hm h1⟩⟩
      · have hun : under (2 * a + 1) n := by
          rcases under_comp (by omega) (by omega) m hu hm with h' | h'
          · exact h'
          · have := under_le h'
            by_cases e2 : n = 2 * a
            · rw [e2] at h'; exact absurd h' (not_under_sib ha)
            · have e3 : n = 2 * a + 1 := by omega
              rw [e3]; exact under_refl _
        exact Or.inr ⟨e, Or.inr ⟨hun, BelowAt.up t _ _ _ _ (by omega) hun hm h1⟩⟩
  | Need.both r h t, a, n, m, y, ha, hn, hm, hb => by
    rw [BelowAt] at hb ⊢
    by_cases e : n = a
    · refine Or.inl ⟨e, ?_⟩
      rcases hb with ⟨_, hy⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
      · exact hy
      · exact List.mem_append_left _ (inner_sub h y (BelowAt.inner h _ _ _ h1))
      · exact List.mem_append_right _ (inner_sub t y (BelowAt.inner t _ _ _ h1))
    · have h2 := under_twice_le ha hn e
      rcases hb with ⟨e', _⟩ | ⟨_, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
      · subst e'; have := under_le hm; have := under_le hn; omega
      · have hun : under (2 * a) n := by
          rcases under_comp (by omega) (by omega) m hu hm with h' | h'
          · exact h'
          · have := under_le h'
            have e2 : n = 2 * a := by omega
            rw [e2]; exact under_refl _
        exact Or.inr ⟨e, Or.inl ⟨hun, BelowAt.up h _ _ _ _ (by omega) hun hm h1⟩⟩
      · have hun : under (2 * a + 1) n := by
          rcases under_comp (by omega) (by omega) m hu hm with h' | h'
          · exact h'
          · have := under_le h'
            by_cases e2 : n = 2 * a
            · rw [e2] at h'; exact absurd h' (not_under_sib ha)
            · have e3 : n = 2 * a + 1 := by omega
              rw [e3]; exact under_refl _
        exact Or.inr ⟨e, Or.inr ⟨hun, BelowAt.up t _ _ _ _ (by omega) hun hm h1⟩⟩
  | Need.none, a, n, m, y, _, _, _, hb => by rw [BelowAt] at hb; cases hb
  | Need.this r, a, n, m, y, _, _, _, hb => by rw [BelowAt] at hb; cases hb
  | Need.lax g r h t, a, n, m, y, _, hn, hm, hb => by
    rw [BelowAt] at hb ⊢
    obtain ⟨e', hy⟩ := hb
    subst e'
    have := under_le hm; have := under_le hn
    exact ⟨by omega, hy⟩

/-- **The register `y` is the register at the top of the part of the callee's need at the node** (a `%this`,
or the register of a `%both`), walked from the axis `a`. -/
def TopAt : Need → Nat → Nat → Nat → Prop
  | Need.pair h t, a, node, y => node ≠ a ∧ ((under (2 * a) node ∧ TopAt h (2 * a) node y) ∨
        (under (2 * a + 1) node ∧ TopAt t (2 * a + 1) node y))
  | Need.both r h t, a, node, y => (node = a ∧ y = r) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ TopAt h (2 * a) node y) ∨
        (under (2 * a + 1) node ∧ TopAt t (2 * a + 1) node y)))
  | Need.this r, a, node, y => node = a ∧ y = r
  | Need.none, _, _, _ => False
  | Need.lax _ _ _ _, _, _, _ => False

theorem TopAt.mem : ∀ (cn : Need) (a node y : Nat), TopAt cn a node y → y ∈ flattenNeed cn
  | Need.pair h t, a, node, y, ht => by
    rw [TopAt] at ht
    rcases ht with ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact List.mem_append_left _ (TopAt.mem h _ _ _ h1)
    · exact List.mem_append_right _ (TopAt.mem t _ _ _ h1)
  | Need.both r h t, a, node, y, ht => by
    rw [TopAt] at ht
    rcases ht with ⟨_, rfl⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (TopAt.mem h _ _ _ h1))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (TopAt.mem t _ _ _ h1))
  | Need.this r, a, node, y, ht => by
    rw [TopAt] at ht; rw [ht.2]; exact List.mem_cons_self
  | Need.none, a, node, y, ht => by rw [TopAt] at ht; cases ht
  | Need.lax g r h t, a, node, y, ht => by rw [TopAt] at ht; cases ht

/-- **The register at the top of a part stands strictly below the top only of the parts that hold it
strictly**, when the callee's need names no register twice: a `con` of a split, which names the registers at
the tops of an entry and of its halves, names no register strictly below the top at the nodes of the halves,
nor at a node apart from the node of the entry. -/
theorem TopAt.below_strict : ∀ (cn : Need) (a n k y : Nat), (flattenNeed cn).Nodup → 1 ≤ a →
    TopAt cn a n y → BelowAt cn a k y → under k n ∧ k ≠ n
  | Need.pair h t, a, n, k, y, hnd, ha, ht, hb => by
    have hnd' : (flattenNeed h ++ flattenNeed t).Nodup := hnd
    obtain ⟨dh, dt, dx⟩ := List.nodup_append.1 hnd'
    rw [TopAt] at ht; rw [BelowAt] at hb
    obtain ⟨hna, ht⟩ := ht
    rcases ht with ⟨hu, h1⟩ | ⟨hu, h1⟩
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact ⟨under_trans (under_child ha (i := 0) (by omega)) hu, fun e => hna e.symm⟩
      · exact TopAt.below_strict h _ _ _ _ dh (by omega) h1 h2
      · exact absurd rfl (dx y (TopAt.mem h _ _ _ h1) y (inner_sub t y (BelowAt.inner t _ _ _ h2)))
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact ⟨under_trans (under_child ha (i := 1) (by omega)) hu, fun e => hna e.symm⟩
      · exact absurd rfl (dx y (inner_sub h y (BelowAt.inner h _ _ _ h2)) y (TopAt.mem t _ _ _ h1))
      · exact TopAt.below_strict t _ _ _ _ dt (by omega) h1 h2
  | Need.both r h t, a, n, k, y, hnd, ha, ht, hb => by
    have hnd' : (r :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
    obtain ⟨hr, hnd''⟩ := List.nodup_cons.1 hnd'
    obtain ⟨dh, dt, dx⟩ := List.nodup_append.1 hnd''
    rw [TopAt] at ht; rw [BelowAt] at hb
    have hin : y ∈ flattenNeed h ++ flattenNeed t := by
      rcases hb with ⟨_, hy⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact hy
      · exact List.mem_append_left _ (inner_sub h y (BelowAt.inner h _ _ _ h2))
      · exact List.mem_append_right _ (inner_sub t y (BelowAt.inner t _ _ _ h2))
    rcases ht with ⟨_, rfl⟩ | ⟨hna, ht⟩
    · exact absurd hin hr
    rcases ht with ⟨hu, h1⟩ | ⟨hu, h1⟩
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact ⟨under_trans (under_child ha (i := 0) (by omega)) hu, fun e => hna e.symm⟩
      · exact TopAt.below_strict h _ _ _ _ dh (by omega) h1 h2
      · exact absurd rfl (dx y (TopAt.mem h _ _ _ h1) y (inner_sub t y (BelowAt.inner t _ _ _ h2)))
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact ⟨under_trans (under_child ha (i := 1) (by omega)) hu, fun e => hna e.symm⟩
      · exact absurd rfl (dx y (inner_sub h y (BelowAt.inner h _ _ _ h2)) y (TopAt.mem t _ _ _ h1))
      · exact TopAt.below_strict t _ _ _ _ dt (by omega) h1 h2
  | Need.this r, a, n, k, y, _, _, _, hb => by rw [BelowAt] at hb; cases hb
  | Need.none, a, n, k, y, _, _, _, hb => by rw [BelowAt] at hb; cases hb
  | Need.lax g r h t, a, n, k, y, _, _, ht, _ => by rw [TopAt] at ht; cases ht


theorem RegAt.mem : ∀ (cn : Need) (a node y : Nat), RegAt cn a node y → y ∈ flattenNeed cn
  | Need.pair h t, a, node, y, hr => by
    rw [RegAt] at hr
    rcases hr with ⟨_, hy⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact hy
    · exact List.mem_append_left _ (RegAt.mem h _ _ _ h1)
    · exact List.mem_append_right _ (RegAt.mem t _ _ _ h1)
  | Need.both r h t, a, node, y, hr => by
    rw [RegAt] at hr
    rcases hr with ⟨_, hy⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact hy
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (RegAt.mem h _ _ _ h1))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (RegAt.mem t _ _ _ h1))
  | Need.this r, a, node, y, hr => by
    rw [RegAt] at hr; rw [hr.2]; exact List.mem_cons_self
  | Need.none, a, node, y, hr => by rw [RegAt] at hr; cases hr
  | Need.lax g r h t, a, node, y, hr => by rw [RegAt] at hr; exact hr.2

/-- **A register of the part at a node `n` stands strictly below the top only at nodes that hold `n` or that
`n` holds**, when the callee's need names no register twice: an op that names registers of an entry at a soft
label names no register strictly below the top at the node of another label or of a recorded request, these
being apart from the node of the entry ((NODES), (LAB-REQ)). -/
theorem RegAt.below_comp : ∀ (cn : Need) (a n k y : Nat), (flattenNeed cn).Nodup → 1 ≤ a →
    RegAt cn a n y → BelowAt cn a k y → under k n ∨ under n k
  | Need.pair h t, a, n, k, y, hnd, ha, hr, hb => by
    have hnd' : (flattenNeed h ++ flattenNeed t).Nodup := hnd
    obtain ⟨dh, dt, dx⟩ := List.nodup_append.1 hnd'
    rw [RegAt] at hr; rw [BelowAt] at hb
    rcases hr with ⟨rfl, _⟩ | ⟨_, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨hk, _⟩ | ⟨hk, _⟩⟩
      · exact Or.inl (under_refl _)
      · exact Or.inr (under_trans (under_child ha (i := 0) (by omega)) hk)
      · exact Or.inr (under_trans (under_child ha (i := 1) (by omega)) hk)
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact Or.inl (under_trans (under_child ha (i := 0) (by omega)) hu)
      · exact RegAt.below_comp h _ _ _ _ dh (by omega) h1 h2
      · exact absurd rfl (dx y (RegAt.mem h _ _ _ h1) y (inner_sub t y (BelowAt.inner t _ _ _ h2)))
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact Or.inl (under_trans (under_child ha (i := 1) (by omega)) hu)
      · exact absurd rfl (dx y (inner_sub h y (BelowAt.inner h _ _ _ h2)) y (RegAt.mem t _ _ _ h1))
      · exact RegAt.below_comp t _ _ _ _ dt (by omega) h1 h2
  | Need.both r h t, a, n, k, y, hnd, ha, hr, hb => by
    have hnd' : (r :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
    obtain ⟨_, hnd''⟩ := List.nodup_cons.1 hnd'
    obtain ⟨dh, dt, dx⟩ := List.nodup_append.1 hnd''
    rw [RegAt] at hr; rw [BelowAt] at hb
    rcases hr with ⟨rfl, _⟩ | ⟨_, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨hk, _⟩ | ⟨hk, _⟩⟩
      · exact Or.inl (under_refl _)
      · exact Or.inr (under_trans (under_child ha (i := 0) (by omega)) hk)
      · exact Or.inr (under_trans (under_child ha (i := 1) (by omega)) hk)
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact Or.inl (under_trans (under_child ha (i := 0) (by omega)) hu)
      · exact RegAt.below_comp h _ _ _ _ dh (by omega) h1 h2
      · exact absurd rfl (dx y (RegAt.mem h _ _ _ h1) y (inner_sub t y (BelowAt.inner t _ _ _ h2)))
    · rcases hb with ⟨rfl, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact Or.inl (under_trans (under_child ha (i := 1) (by omega)) hu)
      · exact absurd rfl (dx y (inner_sub h y (BelowAt.inner h _ _ _ h2)) y (RegAt.mem t _ _ _ h1))
      · exact RegAt.below_comp t _ _ _ _ dt (by omega) h1 h2
  | Need.this r, a, n, k, y, _, _, _, hb => by rw [BelowAt] at hb; cases hb
  | Need.none, a, n, k, y, _, _, _, hb => by rw [BelowAt] at hb; cases hb
  | Need.lax g r h t, a, n, k, y, _, _, hr, hb => by
    rw [RegAt] at hr; rw [BelowAt] at hb
    rw [hr.1, hb.1]; exact Or.inl (under_refl _)

/-- The register `y` is the register at the top of the need `e`. -/
def TopReg (e : Need) (y : Nat) : Prop := e = Need.this y ∨ ∃ h t, e = Need.both y h t

/-- **A register of a need of (ENT-SHAPE) at a node is a register of the part of the callee's need at the
node, or the register at the top of the need** (which may be a decoration: no register of the callee's need,
rows `uGEntDecor`, `uNEntDecor` of H66). -/
theorem ShapeAt.regAt : ∀ (cn : Need) (a node : Nat) (e : Need), ShapeAt cn a node e →
    ∀ y ∈ flattenNeed e, RegAt cn a node y ∨ TopReg e y
  | Need.pair h t, a, node, e, hs, y, hy => by
    rw [ShapeAt] at hs; rw [RegAt]
    rcases hs with ⟨ha, hr⟩ | ⟨ha, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hr with rfl | ⟨hn, _⟩ | ⟨h', t', r, hn, rfl⟩
      · exact Or.inl (Or.inl ⟨ha, hy⟩)
      · cases hn
      · cases hn
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
        · exact Or.inl (Or.inl ⟨ha, hy'⟩)
    · rcases ShapeAt.regAt h _ _ _ h1 y hy with h2 | h2
      · exact Or.inl (Or.inr ⟨ha, Or.inl ⟨hu, h2⟩⟩)
      · exact Or.inr h2
    · rcases ShapeAt.regAt t _ _ _ h1 y hy with h2 | h2
      · exact Or.inl (Or.inr ⟨ha, Or.inr ⟨hu, h2⟩⟩)
      · exact Or.inr h2
  | Need.both r h t, a, node, e, hs, y, hy => by
    rw [ShapeAt] at hs; rw [RegAt]
    rcases hs with ⟨ha, hr⟩ | ⟨ha, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hr with rfl | ⟨hn, _⟩ | ⟨h', t', r', hn, _⟩
      · exact Or.inl (Or.inl ⟨ha, hy⟩)
      · cases hn
      · cases hn
    · rcases ShapeAt.regAt h _ _ _ h1 y hy with h2 | h2
      · exact Or.inl (Or.inr ⟨ha, Or.inl ⟨hu, h2⟩⟩)
      · exact Or.inr h2
    · rcases ShapeAt.regAt t _ _ _ h1 y hy with h2 | h2
      · exact Or.inl (Or.inr ⟨ha, Or.inr ⟨hu, h2⟩⟩)
      · exact Or.inr h2
  | Need.none, a, node, e, hs, y, hy => by
    rw [ShapeAt] at hs
    have hr : RootR Need.none e := by rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact hr
    rcases hr with rfl | ⟨_, r, rfl⟩ | ⟨h', t', r', hn, _⟩
    · cases hy
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact Or.inr (Or.inl rfl)
      · cases hy'
    · cases hn
  | Need.this r, a, node, e, hs, y, hy => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩
    · rcases hr with rfl | ⟨hn, _⟩ | ⟨h', t', r', hn, _⟩
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact Or.inr (Or.inl rfl)
        · cases hy'
      · cases hn
      · cases hn
    · rcases hr with rfl | ⟨_, r2, rfl⟩ | ⟨h', t', r', hn, _⟩
      · cases hy
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact Or.inr (Or.inl rfl)
        · cases hy'
      · cases hn
  | Need.lax g r h t, a, node, e, hs, y, hy => by
    rw [ShapeAt] at hs; rw [RegAt]
    rcases hs with ⟨ha, hr⟩ | ⟨_, hr⟩
    · rcases hr with rfl | ⟨hn, _⟩ | ⟨h', t', r', hn, _⟩
      · exact Or.inl ⟨ha, hy⟩
      · cases hn
      · cases hn
    · rcases hr with rfl | ⟨_, r2, rfl⟩ | ⟨h', t', r', hn, _⟩
      · cases hy
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact Or.inr (Or.inl rfl)
        · cases hy'
      · cases hn

theorem RegAt.ge : ∀ (cn : Need) (a n y : Nat), RegAt cn a n y → a ≤ n
  | Need.pair h t, a, n, y, hr => by
    rw [RegAt] at hr
    rcases hr with ⟨e, _⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · omega
    · have := RegAt.ge h _ _ _ h1; omega
    · have := RegAt.ge t _ _ _ h1; omega
  | Need.both r h t, a, n, y, hr => by
    rw [RegAt] at hr
    rcases hr with ⟨e, _⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · omega
    · have := RegAt.ge h _ _ _ h1; omega
    · have := RegAt.ge t _ _ _ h1; omega
  | Need.this r, a, n, y, hr => by rw [RegAt] at hr; omega
  | Need.none, a, n, y, hr => by rw [RegAt] at hr; cases hr
  | Need.lax g r h t, a, n, y, hr => by rw [RegAt] at hr; omega

theorem TopAt.regAt : ∀ (cn : Need) (a n y : Nat), TopAt cn a n y → RegAt cn a n y
  | Need.pair h t, a, n, y, ht => by
    rw [TopAt] at ht; rw [RegAt]
    rcases ht with ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨hu, TopAt.regAt h _ _ _ h1⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨hu, TopAt.regAt t _ _ _ h1⟩⟩
  | Need.both r h t, a, n, y, ht => by
    rw [TopAt] at ht; rw [RegAt]
    rcases ht with ⟨hna, rfl⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨hna, List.mem_cons_self⟩
    · exact Or.inr ⟨hne, Or.inl ⟨hu, TopAt.regAt h _ _ _ h1⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨hu, TopAt.regAt t _ _ _ h1⟩⟩
  | Need.this r, a, n, y, ht => by rw [TopAt] at ht; rw [RegAt]; exact ht
  | Need.none, a, n, y, ht => by rw [TopAt] at ht; cases ht
  | Need.lax g r h t, a, n, y, ht => by rw [TopAt] at ht; cases ht

/-- A register of the part of the callee's need at a node stands strictly below the top at no node (not 0)
that is apart from it. -/
theorem RegAt.not_below_apart {cn : Need} {n k y : Nat} (hnd : (flattenNeed cn).Nodup) (hr : RegAt cn 1 n y)
    (hk0 : k ≠ 0) (hap : NApart n k) : ¬ BelowAt cn 1 k y := fun hb => by
  have hn := RegAt.ge cn 1 n y hr
  rcases hap with h | h | ⟨h1, h2⟩
  · omega
  · exact hk0 h
  · rcases RegAt.below_comp cn 1 n k y hnd (Nat.le_refl 1) hr hb with h' | h'
    · exact h2 h'
    · exact h1 h'

/-- An op that names only registers of an entry of (ENT-REG) names no register strictly below the top at a node
apart from the node of the entry: the nodes of the other labels of the call and of its recorded requests. -/
theorem RegsE.not_below {cn : Need} {node k y : Nat} {e : Need} (hnd : (flattenNeed cn).Nodup)
    (h : RegsE cn node e) (hy : y ∈ flattenNeed e) (hk0 : k ≠ 0) (hap : NApart node k) : ¬ BelowAt cn 1 k y := by
  rcases h y hy with hr | hno
  · exact hr.not_below_apart hnd hk0 hap
  · exact not_belowAt_of_not_mem hno

/-- (ENT-REG) at the prefix 1 from (ENT-SHAPE) and (ENT-DECOR). -/
theorem ShapeAt.regsE {cn : Need} {node : Nat} {e : Need} (hs : ShapeAt cn 1 node e)
    (hdec : ∀ y, TopReg e y → TopAt cn 1 node y ∨ y ∉ flattenNeed cn) : RegsE cn node e := by
  intro y hy
  rcases ShapeAt.regAt cn 1 node e hs y hy with h | h
  · exact Or.inl h
  · rcases hdec y h with h' | h'
    · exact Or.inl (TopAt.regAt cn 1 node y h')
    · exact Or.inr h'

theorem RootR.innerL {n e : Need} (h : RootR n e) : ∀ x ∈ innerRegs n, x ∈ innerRegs e := by
  rcases h with rfl | ⟨rfl, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact fun x hx => hx
  · intro x hx; cases hx
  · intro x hx; exact hx

/-- **A register strictly below the top of the callee's need at the node of a need of (ENT-SHAPE) is a register
strictly below the top of that need** (the converse of `ShapeAt.belowAt`): what is `BelowAt` at the node of a
soft label is a register of the entry at the label. -/
theorem ShapeAt.below_inner : ∀ (cn : Need) (a node : Nat) (e : Need), 1 ≤ a → ShapeAt cn a node e →
    ∀ x, BelowAt cn a node x → x ∈ innerRegs e
  | Need.pair h t, a, node, e, ha, hs, x, hb => by
    rw [ShapeAt] at hs; rw [BelowAt] at hb
    rcases hs with ⟨hna, hr⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hb with ⟨_, hx⟩ | ⟨hne, _⟩
      · exact hr.innerL x hx
      · exact absurd hna hne
    · rcases hb with ⟨hna, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨hu', _⟩⟩
      · exact absurd hna hne
      · exact ShapeAt.below_inner h _ _ _ (by omega) h1 x h2
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
    · rcases hb with ⟨hna, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, h2⟩⟩
      · exact absurd hna hne
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu' hu) (by omega)
      · exact ShapeAt.below_inner t _ _ _ (by omega) h1 x h2
  | Need.both r h t, a, node, e, ha, hs, x, hb => by
    rw [ShapeAt] at hs; rw [BelowAt] at hb
    rcases hs with ⟨hna, hr⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hb with ⟨_, hx⟩ | ⟨hne, _⟩
      · exact hr.innerL x hx
      · exact absurd hna hne
    · rcases hb with ⟨hna, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨hu', _⟩⟩
      · exact absurd hna hne
      · exact ShapeAt.below_inner h _ _ _ (by omega) h1 x h2
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
    · rcases hb with ⟨hna, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, h2⟩⟩
      · exact absurd hna hne
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu' hu) (by omega)
      · exact ShapeAt.below_inner t _ _ _ (by omega) h1 x h2
  | Need.none, a, node, e, _, _, x, hb => by rw [BelowAt] at hb; cases hb
  | Need.this r, a, node, e, _, _, x, hb => by rw [BelowAt] at hb; cases hb
  | Need.lax g r h t, a, node, e, _, hs, x, hb => by
    rw [ShapeAt] at hs; rw [BelowAt] at hb
    rcases hs with ⟨_, hr⟩ | ⟨hne, _⟩
    · exact hr.innerL x hb.2
    · exact absurd hb.1 hne

theorem TopReg.topAt_self {h : Need} {y : Nat} (ht : TopReg h y) (b : Nat) : TopAt h b b y := by
  rcases ht with rfl | ⟨a, c, rfl⟩
  · rw [TopAt]; exact ⟨rfl, rfl⟩
  · rw [TopAt]; exact Or.inl ⟨rfl, rfl⟩

theorem TopReg.mem {h : Need} {y : Nat} (ht : TopReg h y) : y ∈ flattenNeed h := by
  rcases ht with rfl | ⟨a, c, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_self

/-- The register that `+must` gives a need is new or the register at its top. -/
theorem MustN.regTop {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) : N ≤ hr ∨ TopReg h hr := by
  cases M with
  | both r a b => exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  | this r => exact Or.inr (Or.inl rfl)
  | pair p q r hr => exact Or.inl hr
  | none r hr => exact Or.inl hr

/-- **The registers at the tops of the halves of a `%both` of (ENT-SHAPE) at a node are the registers at the
tops of the callee's need at the halves of the node.** -/
theorem ShapeAt.topAt_half : ∀ (cn : Need) (a node r : Nat) (h t : Need), 1 ≤ a →
    ShapeAt cn a node (Need.both r h t) →
    (∀ y, TopReg h y → TopAt cn a (2 * node) y) ∧ (∀ y, TopReg t y → TopAt cn a (2 * node + 1) y)
  | Need.pair h' t', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨hna, hr⟩ | ⟨hna, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, he⟩
      · cases he
      · cases hn
      · cases hn; cases he; subst hna
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [TopAt]; exact ⟨by omega, Or.inl ⟨under_refl _, hy.topAt_self _⟩⟩
        · rw [TopAt]; exact ⟨by omega, Or.inr ⟨under_refl _, hy.topAt_self _⟩⟩
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half h' (2 * a) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half t' (2 * a + 1) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
  | Need.both r' h' t', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨hna, hr⟩ | ⟨hna, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he; subst hna
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [TopAt]; exact Or.inr ⟨by omega, Or.inl ⟨under_refl _, hy.topAt_self _⟩⟩
        · rw [TopAt]; exact Or.inr ⟨by omega, Or.inr ⟨under_refl _, hy.topAt_self _⟩⟩
      · cases hn
      · cases hn
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half h' (2 * a) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half t' (2 * a + 1) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
  | Need.none, a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    have hr : RootR Need.none (Need.both r h t) := by rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact hr
    rcases hr with he | ⟨_, r2, he⟩ | ⟨h2, t2, r2, hn, _⟩
    · cases he
    · cases he
    · cases hn
  | Need.this r', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases hn
      · cases hn
    · rcases hr with he | ⟨_, r2, he⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases he
      · cases hn
  | Need.lax g r' h' t', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases hn
      · cases hn
    · rcases hr with he | ⟨_, r2, he⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases he
      · cases hn

/-- **(ENT-DECOR) from (ENT-SHAPE) and (ENT-REG)**: the register at the top of a need of (ENT-SHAPE) that
names no register twice, when it is a register of the callee's part at the node, is the register at the top of
that part (a decoration is no register of the part: it would stand twice in the need). -/
theorem ShapeAt.decor : ∀ (cn : Need) (a node : Nat) (e : Need) (y : Nat), 1 ≤ a → ShapeAt cn a node e →
    (flattenNeed e).Nodup → TopReg e y → RegAt cn a node y → TopAt cn a node y
  | Need.pair h t, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr; rw [TopAt]
    rcases hs with ⟨hna, hrr⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hrr with rfl | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, rfl⟩
      · rcases ht with he | ⟨_, _, he⟩ <;> cases he
      · cases hn
      · cases hn
        rcases ht with he | ⟨_, _, he⟩
        · cases he
        · cases he
          have hnd' : (y :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
          rcases hr with ⟨_, hy⟩ | ⟨hne, _⟩
          · exact absurd hy (List.nodup_cons.1 hnd').1
          · exact absurd hna hne
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨_, r1⟩ | ⟨hu', _⟩⟩
      · exact absurd hna hne
      · exact ⟨hne, Or.inl ⟨hu, ShapeAt.decor h _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, r1⟩⟩
      · exact absurd hna hne
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu' hu) (by omega)
      · exact ⟨hne, Or.inr ⟨hu, ShapeAt.decor t _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
  | Need.both r h t, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr; rw [TopAt]
    rcases hs with ⟨hna, hrr⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hrr with rfl | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · rcases ht with he | ⟨_, _, he⟩
        · cases he
        · cases he; exact Or.inl ⟨hna, rfl⟩
      · cases hn
      · cases hn
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨_, r1⟩ | ⟨hu', _⟩⟩
      · exact absurd hna hne
      · exact Or.inr ⟨hne, Or.inl ⟨hu, ShapeAt.decor h _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, r1⟩⟩
      · exact absurd hna hne
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu' hu) (by omega)
      · exact Or.inr ⟨hne, Or.inr ⟨hu, ShapeAt.decor t _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
  | Need.this r, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr; rw [TopAt]
    exact hr
  | Need.none, a, node, e, y, ha, hs, hnd, ht, hr => by rw [RegAt] at hr; cases hr
  | Need.lax g r h t, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr
    rcases hs with ⟨_, hrr⟩ | ⟨hne, _⟩
    · rcases hrr with rfl | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · rcases ht with he | ⟨_, _, he⟩ <;> cases he
      · cases hn
      · cases hn
    · exact absurd hr.1 hne

/-- (ENT-SHAPE) at the prefix 1 and a node that is not 0 is `ShapeAt`. -/
theorem ShapeE.at_one {cn : Need} {node : Nat} {e : Need} (hn : node ≠ 0) (hs : ShapeE cn node e 1) :
    ShapeAt cn 1 node e := by
  cases e with
  | pair h t =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1
  | both r h t =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1
  | none =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | h1
    · exact absurd h0 hn
    · omega
    · exact h1
  | this r =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1
  | lax g r h t =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1

/-- The register at the top of the need that `+must` gives is new or the register at the top of the need. -/
theorem MustN.topReg {N : Nat} {h nh : Need} {hr y : Nat} (M : MustN N h hr nh) (ht : TopReg nh y) :
    N ≤ y ∨ TopReg h y := by
  cases M with
  | both r a b => exact Or.inr ht
  | this r => exact Or.inr ht
  | pair p q r hr =>
    rcases ht with he | ⟨_, _, he⟩
    · cases he
    · cases he; exact Or.inl hr
  | none r hr =>
    rcases ht with he | ⟨_, _, he⟩
    · cases he; exact Or.inl hr
    · cases he

/-- **(ENT-DECOR) at the halves of `+split-need`**: the register at the top of a half of a need of (ENT-SHAPE)
at a node is the register at the top of the callee's need at the child, or a new register. -/
theorem SplitN.decor {cn : Need} {node N : Nat} {e nh nt : Need} {K : List Pole} (hs : ShapeAt cn 1 node e)
    (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N) :
    (∀ y, TopReg nh y → TopAt cn 1 (2 * node) y ∨ y ∉ flattenNeed cn) ∧
    (∀ y, TopReg nt y → TopAt cn 1 (2 * node + 1) y ∨ y ∉ flattenNeed cn) := by
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  cases S with
  | pair p q =>
    have key := ShapeAt.topAt_half cn 1 node 0 nh nt (Nat.le_refl 1)
      (ShapeAt.root cn 1 node _ _ hs (Or.inr (Or.inr ⟨nh, nt, 0, rfl, rfl⟩)))
    exact ⟨fun y hy => Or.inl (key.1 y hy), fun y hy => Or.inl (key.2 y hy)⟩
  | none =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> (rcases hy with he | ⟨_, _, he⟩ <;> cases he)
  | this r h t hh ht hne =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases hy with he | ⟨_, _, he⟩
      · cases he; exact Or.inr (hnew _ hh)
      · cases he
    · rcases hy with he | ⟨_, _, he⟩
      · cases he; exact Or.inr (hnew _ ht)
      · cases he
  | both r h t hr tr nh nt M1 M2 =>
    have key := ShapeAt.topAt_half cn 1 node r h t (Nat.le_refl 1) hs
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases M1.topReg hy with h1 | h1
      · exact Or.inr (hnew y h1)
      · exact Or.inl (key.1 y h1)
    · rcases M2.topReg hy with h1 | h1
      · exact Or.inr (hnew y h1)
      · exact Or.inl (key.2 y h1)

/-- At a prefix that is not 1 a half keeps the node or goes to the node 0. -/
theorem descend_path {node pre : Nat} (hn : node ≠ 0) (h1 : pre ≠ 1) (i : Nat) :
    (descend (node, pre) i).1 = 0 ∨ (descend (node, pre) i).1 = node := by
  unfold descend softHalves
  by_cases h0 : pre = 0
  · by_cases hi : i = 0 <;> simp [hn, h0, hi]
  · by_cases hc : cap pre = 2 <;> by_cases hi : i = 0 <;> simp [hn, h1, h0, hc, hi]

/-- **`+split-need` hands (ENT-REG) on to both halves**, at the parts that `+soft-split` names them at.  `hP` is
(ENT-PATH) with (ENT-OFF) at the entry: at a prefix that is not 1 the need is a pair whose half beside the way
has no register of the callee's need, nothing, or a `%this` whose register is none of the callee's. -/
theorem RegsE.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hR : RegsE cn node e) (hS : ShapeE cn node e pre) (S : SplitN N e nh nt K)
    (hN : ∀ r ∈ flattenNeed cn, r < N)
    (hreg : ∀ r ∈ flattenNeed nh ++ flattenNeed nt, r ∈ flattenNeed e ∨ N ≤ r)
    (hP : node ≠ 0 → pre ≠ 1 →
      (∃ a b, e = Need.pair a b ∧
        ((descend (node, pre) 0).1 = 0 → ∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧
        ((descend (node, pre) 1).1 = 0 → ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn)) ∨
      e = Need.none ∨ ∃ r, e = Need.this r ∧ r ∉ flattenNeed cn) :
    RegsE cn (descend (node, pre) 0).1 nh ∧ RegsE cn (descend (node, pre) 1).1 nt := by
  obtain ⟨S0, S1⟩ := ShapeE.split hS S
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  by_cases hn : node = 0
  · subst hn
    have h0 : ∀ y ∈ flattenNeed nh ++ flattenNeed nt, y ∉ flattenNeed cn := by
      intro y hy
      rcases hreg y hy with h | h
      · rcases hR y h with hr | hno
        · have := RegAt.ge cn 1 0 y hr; omega
        · exact hno
      · exact hnew y h
    exact ⟨fun y hy => Or.inr (h0 y (List.mem_append_left _ hy)),
      fun y hy => Or.inr (h0 y (List.mem_append_right _ hy))⟩
  by_cases h1 : pre = 1
  · subst h1
    obtain ⟨d0, d1⟩ := descend_one' hn
    rw [d0] at S0 ⊢; rw [d1] at S1 ⊢
    obtain ⟨c0, c1⟩ := SplitN.decor (ShapeE.at_one hn hS) S hN
    exact ⟨ShapeAt.regsE (ShapeE.at_one (by omega) S0) c0, ShapeAt.regsE (ShapeE.at_one (by omega) S1) c1⟩
  · have hoff : ((descend (node, pre) 0).1 = 0 → ∀ y ∈ flattenNeed nh, y ∈ flattenNeed e → y ∉ flattenNeed cn) ∧
        ((descend (node, pre) 1).1 = 0 → ∀ y ∈ flattenNeed nt, y ∈ flattenNeed e → y ∉ flattenNeed cn) := by
      rcases hP hn h1 with ⟨a, b, rfl, ha, hb⟩ | rfl | ⟨r, rfl, hr⟩
      · cases S; exact ⟨fun h y hy _ => ha h y hy, fun h y hy _ => hb h y hy⟩
      · refine ⟨fun _ y _ hy => ?_, fun _ y _ hy => ?_⟩ <;> simp [flattenNeed] at hy
      · refine ⟨fun _ y _ hy => ?_, fun _ y _ hy => ?_⟩ <;>
          (have hyr : y = r := by simpa [flattenNeed] using hy) <;> (subst hyr; exact hr)
    have key : ∀ (i : Nat) (x : Need), (∀ y ∈ flattenNeed x, y ∈ flattenNeed e ∨ N ≤ y) →
        ((descend (node, pre) i).1 = 0 → ∀ y ∈ flattenNeed x, y ∈ flattenNeed e → y ∉ flattenNeed cn) →
        RegsE cn (descend (node, pre) i).1 x := by
      intro i x hx ho y hy
      rcases descend_path hn h1 i with h0 | hs
      · rcases hx y hy with h | h
        · exact Or.inr (ho h0 y hy h)
        · exact Or.inr (hnew y h)
      · rw [hs]
        rcases hx y hy with h | h
        · exact hR y h
        · exact Or.inr (hnew y h)
    exact ⟨key 0 nh (fun y hy => hreg y (List.mem_append_left _ hy)) hoff.1,
      key 1 nt (fun y hy => hreg y (List.mem_append_right _ hy)) hoff.2⟩

/-- **The pieces of `+soft-split`** (Hoon line 5356) are of (ENT-REG) at their labels, when the entry is of
(ENT-REG), (ENT-SHAPE) and (ENT-PATH) with (ENT-OFF) at its label, for a need `cn` whose registers are old. -/
theorem softSplit_regsE {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (cn : Need) (hcn : ∀ r ∈ flattenNeed cn, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → RegsE cn p.node e.sure.ned → ShapeE cn p.node e.sure.ned p.pre →
      (p.node ≠ 0 → p.pre ≠ 1 →
        (∃ a b, e.sure.ned = Need.pair a b ∧
          ((descend (p.node, p.pre) 0).1 = 0 → ∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧
          ((descend (p.node, p.pre) 1).1 = 0 → ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn)) ∨
        e.sure.ned = Need.none ∨ ∃ r, e.sure.ned = Need.this r ∧ r ∉ flattenNeed cn) →
      ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q → RegsE cn q.node b.sure.ned := by
  obtain ⟨p1, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, S, _, _, hrg, _⟩ := softSplit_gate h hd hnl hnd hreg
  intro p hp hR hS hP b hb q hq
  rw [hg] at hp; cases hp
  obtain ⟨_, _, _, _, c3⟩ := mkPiece_st e3
  obtain ⟨_, _, _, f4, c4⟩ := mkPiece_st e4
  obtain ⟨S0, S1⟩ := RegsE.split hR hS S hcn (fun r hr => (hrg r hr).2) hP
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

/-! ## (ENT-PATH) with (ENT-OFF) as a clause, and the three clauses together -/

/-- At a prefix that is neither 0 nor 1 the half on the way keeps the node with the rest of the prefix, and the
half beside the way goes to the node 0. -/
theorem descend_way {node pre : Nat} (hn : node ≠ 0) (h1 : pre ≠ 1) (h0 : pre ≠ 0) :
    (cap pre = 2 → descend (node, pre) 0 = (node, mas pre) ∧ descend (node, pre) 1 = (0, 1)) ∧
    (cap pre ≠ 2 → descend (node, pre) 0 = (0, 1) ∧ descend (node, pre) 1 = (node, mas pre)) := by
  unfold descend softHalves
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp [hn, h1, h0, hc]

/-- (ENT-PATH) with (ENT-OFF) in the form that `RegsE.split` and `softSplit_bondPos'` ask. -/
theorem PathE.off {cn e : Need} {pre node : Nat} (hP : PathE cn e pre) (hn : node ≠ 0) (h1 : pre ≠ 1) :
    (∃ a b, e = Need.pair a b ∧
      ((descend (node, pre) 0).1 = 0 → ∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧
      ((descend (node, pre) 1).1 = 0 → ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn)) ∨
    e = Need.none ∨ ∃ r, e = Need.this r ∧ r ∉ flattenNeed cn := by
  cases e with
  | pair a b =>
    rw [PathE] at hP
    rcases hP with hp | ⟨hp, ha, hb⟩ | ⟨h0, _, ⟨hc, hb, _⟩ | ⟨hc, ha, _⟩⟩
    · exact absurd hp h1
    · exact Or.inl ⟨a, b, rfl, fun _ => ha, fun _ => hb⟩
    · refine Or.inl ⟨a, b, rfl, fun hd => ?_, fun _ => hb⟩
      rw [((descend_way hn h1 h0).1 hc).1] at hd; exact absurd hd hn
    · refine Or.inl ⟨a, b, rfl, fun _ => ha, fun hd => ?_⟩
      rw [((descend_way hn h1 h0).2 hc).2] at hd; exact absurd hd hn
  | none => exact Or.inr (Or.inl rfl)
  | this r =>
    rw [PathE] at hP
    rcases hP with hp | hp
    · exact absurd hp h1
    · exact Or.inr (Or.inr ⟨r, rfl, hp⟩)
  | both r h t => rw [PathE] at hP; exact absurd hP h1
  | lax g r h t => rw [PathE] at hP; exact absurd hP h1

/-- **`+split-need` hands (ENT-PATH) with (ENT-OFF) on to both halves**, at the parts that `+soft-split` names
them at. -/
theorem PathE.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hP : PathE cn e pre) (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N) :
    PathE cn nh (descend (node, pre) 0).2 ∧ PathE cn nt (descend (node, pre) 1).2 := by
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  by_cases hn : node = 0
  · subst hn; rw [descend_zero, descend_zero]; exact ⟨PathE.one _ _, PathE.one _ _⟩
  by_cases h1 : pre = 1
  · subst h1
    obtain ⟨d0, d1⟩ := descend_one' hn
    rw [d0, d1]; exact ⟨PathE.one _ _, PathE.one _ _⟩
  by_cases h0 : pre = 0
  · subst h0; rw [descend_pre0 hn, descend_pre0 hn]; exact ⟨PathE.one _ _, PathE.one _ _⟩
  obtain ⟨w2, w3⟩ := descend_way hn h1 h0
  cases S with
  | pair _ _ =>
    rw [PathE] at hP
    rcases hP with hp | ⟨hp, _⟩ | ⟨_, _, ⟨hc, _, hp⟩ | ⟨hc, _, hp⟩⟩
    · exact absurd hp h1
    · exact absurd hp h0
    · rw [(w2 hc).1, (w2 hc).2]; exact ⟨hp, PathE.one _ _⟩
    · rw [(w3 hc).1, (w3 hc).2]; exact ⟨PathE.one _ _, hp⟩
  | none => exact ⟨by simp [PathE], by simp [PathE]⟩
  | this r h t hh ht hne =>
    exact ⟨by rw [PathE]; exact Or.inr (hnew _ hh), by rw [PathE]; exact Or.inr (hnew _ ht)⟩
  | both r h t hr tr nh nt M1 M2 => rw [PathE] at hP; exact absurd hP h1

/-- **`+split-need` hands the three clauses on to both halves.** -/
theorem EntR.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hE : EntR cn node e pre) (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N)
    (hreg : ∀ r ∈ flattenNeed nh ++ flattenNeed nt, r ∈ flattenNeed e ∨ N ≤ r) :
    EntR cn (descend (node, pre) 0).1 nh (descend (node, pre) 0).2 ∧
    EntR cn (descend (node, pre) 1).1 nt (descend (node, pre) 1).2 := by
  obtain ⟨s0, s1⟩ := ShapeE.split hE.shape S
  obtain ⟨r0, r1⟩ := RegsE.split hE.regs hE.shape S hN hreg (fun hn h1 => hE.path.off hn h1)
  obtain ⟨p0, p1⟩ := PathE.split (node := node) hE.path S hN
  exact ⟨⟨s0, r0, p0⟩, ⟨s1, r1, p1⟩⟩

/-- **The pieces of `+soft-split`** (Hoon line 5356) meet the three clauses at their labels when the entry does
at its label, for a need `cn` whose registers are old. -/
theorem softSplit_entR {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (cn : Need) (hcn : ∀ r ∈ flattenNeed cn, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → EntR cn p.node e.sure.ned p.pre →
      ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q → EntR cn q.node b.sure.ned q.pre := by
  obtain ⟨p1, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, S, _, _, hrg, _⟩ := softSplit_gate h hd hnl hnd hreg
  intro p hp hE b hb q hq
  rw [hg] at hp; cases hp
  obtain ⟨_, _, _, _, c3⟩ := mkPiece_st e3
  obtain ⟨_, _, _, f4, c4⟩ := mkPiece_st e4
  obtain ⟨S0, S1⟩ := EntR.split hE S hcn (fun r hr => (hrg r hr).2)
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

/-! ## `+soft-into`: the new part and the siblings of the way -/

theorem PathE.from0 {cn e : Need} (hP : PathE cn e 0) (ax : Nat) (hax : 2 ≤ ax) : PathE cn (fromPath e ax) 0 := by
  have hoff := PathE.zero_off hP
  rw [zfromPath_step _ hax]
  have hfl := flatten_fromPath e (mas ax) (mas_pos ax hax)
  have hno : ∀ y ∈ flattenNeed Need.none, y ∉ flattenNeed cn := fun y hy => by simp [flattenNeed] at hy
  have hof : ∀ y ∈ flattenNeed (fromPath e (mas ax)), y ∉ flattenNeed cn := by
    intro y hy
    rw [hfl] at hy
    exact hoff y hy
  by_cases hc : cap ax = 2
  · rw [if_pos hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hof, hno⟩)
  · rw [if_neg hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hno, hof⟩)

/-- The three clauses of the need of the noun that holds the noun at `ax`, at the place that `+soft-from` and
`+soft-make` give: the node kept, the prefix grown by `ax` (1 at the node 0). -/
theorem EntR.grow {cn : Need} {node : Nat} {e : Need} {pre : Nat} (hE : EntR cn node e pre) (ax : Nat)
    (hax : 2 ≤ ax) : EntR cn node (fromPath e ax) (if node = 0 then 1 else Hoon.pegF ax pre) := by
  by_cases hn : node = 0
  · subst hn
    rw [if_pos rfl]
    exact ⟨ShapeE.zero _ _ _, RegsE.from hE.regs ax (by omega), PathE.one _ _⟩
  rw [if_neg hn]
  by_cases h0 : pre = 0
  · subst h0
    rw [zpeg_zero]
    exact ⟨ShapeE.pre0 _ _ _, RegsE.from hE.regs ax (by omega), PathE.from0 hE.path ax hax⟩
  · exact EntR.from (by omega) hE ax (by omega)

theorem EntR.none0 (cn : Need) (pre : Nat) : EntR cn 0 Need.none pre :=
  ⟨ShapeE.zero _ _ _, fun y hy => by simp [flattenNeed] at hy, by simp [PathE]⟩

/-- **The need of the new part of `+soft-into` meets the three clauses at the place down the way.** -/
theorem IntoN.wayEntR {cn : Need} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) → ∀ np : Nat × Nat, EntR cn np.1 ned np.2 →
    EntR cn (wayPl np sibs).1 nd (wayPl np sibs).2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ np hs; unfold wayPl; exact hs
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn np hs
    obtain ⟨S0, S1⟩ := EntR.split (node := np.1) (pre := np.2) hs S hcn (fun r hr => (hregs r hr).2)
    rw [wayPl]
    apply ih (fun r hr => by have := hcn r hr; omega)
    cases h
    · exact S1
    · exact S0

/-- **The pieces of the siblings of the way meet the three clauses**: the need of a sibling at its half of the
place (`EntR.split`), then asked of the whole edited noun at the prefix grown by its axis (`EntR.grow`). -/
theorem IntoN.sibEntR {cn : Need} {p : SoftPart} :
    ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) →
    ∀ (s : Nat) (np : Nat × Nat) (L : PieceL), 1 ≤ s → Jp p.node p.pre s np →
    SibL p s sibs L → EntR cn np.1 ned np.2 →
    ∀ x ∈ L, sureEmpty x.2.1 = false → EntR cn x.1.1 x.2.1.ned x.1.2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro _ s np L _ _ hL _ x hx
    cases hL
    cases hx
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn s np L hs hJ hL hsh x hx he
    obtain ⟨S0, S1⟩ := EntR.split (node := np.1) (pre := np.2) hsh S hcn (fun r hr => (hregs r hr).2)
    cases hL with
    | cons _ _ _ _ L' pl b hpl hrest =>
      rcases List.mem_cons.1 hx with rfl | hx
      · have hoff : (if h then nt else nh) ≠ Need.none := by
          intro e0
          have he' : sureEmpty (⟨if (if h then nt else nh) = Need.none then Need.none
              else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0)), HoonSet.empty⟩ : Sure LS) =
              false := he
          rw [if_pos e0, sureEmpty_none] at he'
          cases he'
        obtain ⟨node, pre, hr, epl⟩ := hpl hoff
        show EntR cn pl.1 (if (if h then nt else nh) = Need.none then Need.none
          else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0))) pl.2
        rw [if_neg hoff, epl]
        show EntR cn node _ (if node = 0 then 1 else Hoon.pegF (2 * s + (if h then 1 else 0)) pre)
        have hd := hJ (if h then 1 else 0) (by cases h <;> decide) (node, pre) hr
        have hoffS : EntR cn node (if h then nt else nh) pre := by
          cases h
          · have e1 : (node, pre) = descend np 0 := hd
            have a1 : node = (descend np 0).1 := congrArg Prod.fst e1
            have a2 : pre = (descend np 0).2 := congrArg Prod.snd e1
            show EntR cn node nh pre
            rw [a1, a2]; exact S0
          · have e1 : (node, pre) = descend np 1 := hd
            have a1 : node = (descend np 1).1 := congrArg Prod.fst e1
            have a2 : pre = (descend np 1).2 := congrArg Prod.snd e1
            show EntR cn node nt pre
            rw [a1, a2]; exact S1
        exact EntR.grow hoffS _ (by cases h <;> simp <;> omega)
      · refine ih (fun r hr => by have := hcn r hr; omega) (2 * s + (if h then 0 else 1))
          (descend np (if h then 0 else 1)) L' (by omega)
          (Jp.step hJ hs (by cases h <;> decide)) hrest ?_ x hx he
        cases h
        · exact S1
        · exact S0

set_option maxHeartbeats 800000 in
/-- **The pieces of `+soft-into`** (Hoon line 5368) meet the three clauses at their labels when the entry does
at its label, for a need `cn` whose registers are old. -/
theorem softInto_entR {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (cn : Need) (hcn : ∀ r ∈ flattenNeed cn, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → EntR cn p.node e.sure.ned p.pre →
      ∀ b ∈ bd ++ out, ∀ q, HoonMap.get s'.sofp b.o = some q → EntR cn q.node b.sure.ned q.pre := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, hdl, hloop⟩ := softInto_eq h
  unfold intoSure at hs
  cases hk : intoLok axe e.sure.lok with
  | none => rw [hk] at hs; cases hs
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hn : intoNeed axe e.sure.ned p.o s.g with
    | none => rw [hn] at hs; cases hs
    | some rr =>
      obtain ⟨⟨nd, nr⟩, g2⟩ := rr
      rw [hn] at hs
      simp only [Option.map_some] at hs
      cases hs
      obtain ⟨ha, sibs, K, I, enr, hprep⟩ := intoNeed_spec hn hok.nodrop hnl hnd hreg
      have hloop' : softIntoLoop p e.way bd' (rollSibs sibs) 1 axe bl sl = some ((bd, out), s') := by
        rw [← enr]; exact hloop
      obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_spec p e.way bd' I 1 bl sl s' (bd, out) (Nat.le_refl 1) hloop'
      cases eres
      have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
      have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
        intro l q hq
        rw [HoonMap.get_del] at hq
        by_cases hl' : l = e.o
        · rw [if_pos hl'] at hq; cases hq
        · rw [if_neg hl'] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
      have hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩
          ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) s' :=
        Mk.cons e3 (Mk.cons e4 mL)
      obtain ⟨_, _, _, _, _, hP, _⟩ := hmk.st hlabB
      have hNE := hmk.nonempty
      intro p0 hp0 hE b hb q hq
      rw [hg] at hp0; cases hp0
      -- a piece with an entry: the entry is at the label of the piece, with the need of the piece
      have key : ∀ x ∈ ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L), b ∈ x.2.2 →
          (sureEmpty x.2.1 = false → EntR cn x.1.1 x.2.1.ned x.1.2) →
          EntR cn q.node b.sure.ned q.pre := by
        intro x hx hbx hX
        have hX' := hX (hNE x hx b hbx)
        rcases hP x hx with ⟨e0, _⟩ | ⟨l, e1, _, _, hl1⟩
        · rw [e0] at hbx; cases hbx
        · rw [e1] at hbx
          have hbe := List.mem_singleton.1 hbx
          subst hbe
          have hq' : HoonMap.get s'.sofp l = some q := hq
          rw [hl1] at hq'
          cases hq'
          exact hX'
      rcases List.mem_append.1 hb with hb | hb
      · -- the new part
        refine key _ List.mem_cons_self hb (fun he => ?_)
        obtain ⟨node, pre, hr, edd⟩ := hdd he
        show EntR cn dd.1 nd dd.2
        rw [edd]
        show EntR cn node nd (if node = 0 then 1 else Hoon.pegF 1 pre)
        have W : EntR cn node nd pre := by
          by_cases h1 : axe = 1
          · subst h1
            obtain ⟨end', _⟩ := I.stop_nd (Nat.le_refl 1)
            rw [end']
            rcases softRel_one hr with ⟨a0, h0, h1'⟩ | ⟨_, a1, a2⟩
            · have hr0 : RegsE cn 0 e.sure.ned := by rw [← a0]; exact hE.regs
              rw [h0, h1']
              exact ⟨ShapeE.zero _ _ _, hr0, PathE.one _ _⟩
            · rw [a1, a2]; exact hE
          · obtain ⟨e1, _⟩ := wayPl_rel I (by omega) 1 (p.node, p.pre) (Nat.le_refl 1) (Jp.base _ _) (node, pre)
              (by rw [zpeg_one_left]; exact hr)
            have W := I.wayEntR (cn := cn) hcn (p.node, p.pre) hE
            rw [← e1] at W
            exact W
        by_cases hn0 : node = 0
        · subst hn0
          rw [if_pos rfl]
          exact ⟨ShapeE.zero _ _ _, W.regs, PathE.one _ _⟩
        · rw [if_neg hn0, zpeg_one_left]; exact W
      · rcases List.mem_append.1 hb with hb | hb
        · -- a sibling of the way
          obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.1 hb
          have hxL : x ∈ L := List.mem_reverse.1 hx
          exact key x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxL)) hbx
            (I.sibEntR (cn := cn) hcn 1 (p.node, p.pre) L (Nat.le_refl 1) (Jp.base _ _) sL hE x hxL)
        · -- the looks of the edited noun
          refine key _ (List.mem_cons_of_mem _ List.mem_cons_self) hb (fun he => ?_)
          rw [hdl he]
          exact EntR.none0 _ _

/-- The pieces of `+soft-split` meet `EntTr`. -/
theorem softSplit_entTr {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q →
      EntTr s.g.re p e.sure.ned q b.sure.ned :=
  fun p hp b hb q hq cn hcn hE => softSplit_entR h hd hnl hnd hreg cn hcn p hp hE b hb q hq

/-- The pieces of `+soft-into` meet `EntTr`. -/
theorem softInto_entTr {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bd ++ out, ∀ q, HoonMap.get s'.sofp b.o = some q →
      EntTr s.g.re p e.sure.ned q b.sure.ned :=
  fun p hp b hb q hq cn hcn hE => softInto_entR h hok hnl hnd hreg cn hcn p hp hE b hb q hq

end Formalization.SkaModel.RunSpec
