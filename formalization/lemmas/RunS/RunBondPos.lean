import lemmas.RunS.RunSoftShape

/-!
# (BOND-POS): fact (F) of the recorded requests, by position in the callee's need (track RN1, Fable 5.2,
thirty-third run, 2026-12-21)

Fact (F) of a recorded request (`ReqFree` of `RunSoftTries.lean`, the field `rfree` of `S1Rest`) says that no op
of the body of the block of the bond names a register of the need of a try of the request.  It speaks of the cut
of the request.  This file states the same by POSITION in the callee's need, which is what the gates of a soft
call can keep, and proves that (F) follows:

* `BelowAt cn a node x`: the register `x` stands strictly below the top of the part of the callee's need `cn`
  at the node `node` (the walk of `ShapeAt`, from the axis `a`);
* `ShapeAt.belowAt`, `shape_triesAt`: a register of the need of a try of a need of (ENT-SHAPE) at a node stands
  strictly below the top of the callee's need at that node, and the node is not 0;
* **(BOND-POS)**, `BondPos s`: no op of the body of the block of the bond of an open call names a register that
  stands strictly below the top of the callee's need at the node of a recorded request of the call, or at the
  node of a soft label of the call (a node 0 is no part of the callee's subject and is left out);
* **`reqFree_of_bondPos`**: (BOND-POS) and (REQ-SHAPE) give (F) of every recorded request.

(BOND-POS) is NOT proved of `+run` here: it is a candidate clause, EXECUTED as the rows `s7BondPosR` (the nodes
of the recorded requests) and `s7BondPosL` (the nodes of the soft labels) of the harness H66
(`relink/h66/mkh66.py`); the counts are in section 4.89 of the report.  The clause over the labels is what an
induction over the gates needs: a request is recorded at the node of a label that is retired (or under it), so
the half over the requests alone is not kept by a step.  Why it is kept, read and not proved: a gate puts into
the bond only ops that name the register at the top of an entry at a label of the call and the registers at the
tops of its halves (`con` of a split), or the registers of the known leaves of the entry (`imm` of `+mede`);
by (ENT-SHAPE) each is the register at the top of the callee's need at a node at or under the node of the label,
or no register of the callee's need at all (row `uGEntDecor` / `uNEntDecor` of H66); the callee's need names no
register twice (`CallShape.nodup`), and the nodes of the other labels and of the recorded requests are apart
from the node of the label ((NODES), (LAB-REQ) of `ReqN`).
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

/-- **Every register of the need of a try of a need of (ENT-SHAPE) stands strictly below the top of the
callee's need at the node, and the node is not 0** (`shape_tries` by position). -/
theorem shape_triesAt (sur : NeedOrd) (k : Sock) (cn : Need) (node : Nat) :
    ∀ (e : Need) (pre : Nat), ShapeE cn node e pre →
    ∀ x ∈ triesRegs (cutTops sur k e node pre), node ≠ 0 ∧ BelowAt cn 1 node x
  | Need.none, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.lax _ _ _ _, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.this r, pre, _, x, hx => by
    by_cases h1 : pre = 1
    · subst h1; rw [triesRegs_this] at hx; cases hx
    · rw [cutTops, if_neg (fun hc => h1 hc.2)] at hx; cases hx
  | Need.pair h t, pre, hs, x, hx => by
    by_cases hn : node = 0
    · subst hn; rw [cutTops_zero] at hx; cases hx
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · exact absurd rfl hn
    · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
      cases hx
    · exact ⟨hn, ShapeAt.belowAt cn 1 node _ hs x (tries_inner sur k _ _ x hx)⟩
    · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
      by_cases h0 : pre = 0
      · rw [if_pos h0] at hx; cases hx
      · rw [if_neg h0] at hx
        rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · rw [if_pos hc] at hx; exact shape_triesAt sur k cn node h (mas pre) hs x hx
        · rw [if_neg hc] at hx; exact shape_triesAt sur k cn node t (mas pre) hs x hx
  | Need.both r h t, pre, hs, x, hx => by
    by_cases hn : node = 0
    · subst hn; rw [cutTops_zero] at hx; cases hx
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · exact absurd rfl hn
    · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
      cases hx
    · exact ⟨hn, ShapeAt.belowAt cn 1 node _ hs x (tries_inner sur k _ _ x hx)⟩
    · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
      by_cases h0 : pre = 0
      · rw [if_pos h0] at hx; cases hx
      · rw [if_neg h0] at hx
        rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · rw [if_pos hc] at hx; exact shape_triesAt sur k cn node h (mas pre) hs x hx
        · rw [if_neg hc] at hx; exact shape_triesAt sur k cn node t (mas pre) hs x hx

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


/-- **The register `y` is a register of the part of the callee's need at the node** (its top included), walked
from the axis `a`. -/
def RegAt : Need → Nat → Nat → Nat → Prop
  | Need.pair h t, a, node, y => (node = a ∧ y ∈ flattenNeed (Need.pair h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ RegAt h (2 * a) node y) ∨
        (under (2 * a + 1) node ∧ RegAt t (2 * a + 1) node y)))
  | Need.both r h t, a, node, y => (node = a ∧ y ∈ flattenNeed (Need.both r h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ RegAt h (2 * a) node y) ∨
        (under (2 * a + 1) node ∧ RegAt t (2 * a + 1) node y)))
  | Need.this r, a, node, y => node = a ∧ y = r
  | Need.none, _, _, _ => False
  | Need.lax g r h t, a, node, y => node = a ∧ y ∈ flattenNeed (Need.lax g r h t)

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

/-- **(ENT-REG)**, the one clause of the registers of an entry at a soft label against the callee's need that
the gates use: every register of the entry's need is a register of the part of the callee's need at the node of
the label, or no register of the callee's need.  (At a node 0 the first is impossible.)  A CANDIDATE clause of
the class: from (ENT-SHAPE) and (ENT-DECOR) at the prefix 1 (`ShapeAt.regsE`); at another prefix it is
(ENT-OFF) on top.  Rows: `uGEntDecor`, `uGEntOff`, `uGEntZero` and the `uN` ones (H66, H67). -/
def RegsE (cn : Need) (node : Nat) (e : Need) : Prop :=
  ∀ y ∈ flattenNeed e, RegAt cn 1 node y ∨ y ∉ flattenNeed cn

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

/-- **(BOND-POS)**: no op of the body of the block of the bond of an open call names a register that stands
strictly below the top of the callee's need at the node of a recorded request of the call (first half), or at
the node of a soft label of the call (second half).  A node 0 is no part of the callee's subject and is left
out.  A CANDIDATE clause: executed (harness H66, rows `s7BondPosR`, `s7BondPosL`), not proved of `+run`. -/
def BondPos (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ bO, HoonMap.get s.g.blocks o = some bO →
    ∀ op ∈ bO.body, ∀ y ∈ Opt.poleRegs op,
      (∀ q ∈ c.req, q.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 q.2.2.1 y) ∧
      ∀ l p, HoonMap.get s.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node y

/-- A state with no soft call open has (BOND-POS). -/
theorem BondPos.none {s : GenSf TM} (h : SoftNone s) : BondPos s :=
  fun o c hc => by rw [h o] at hc; cases hc

theorem under_one_all : ∀ n, 1 ≤ n → under 1 n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases e : n = 1
    · subst e; exact under_refl 1
    · exact (under_iff (Nat.le_refl 1) n).2 (Or.inr ⟨by omega, ih (n / 2) (by omega) (by omega)⟩)

/-- **What a step owes to (BOND-POS)** (the frame that the gates of a soft call are to pay; used by no law
yet).  A step keeps (BOND-POS) when (1) every open call behind it is the open call at the same block before it,
with the same callee's need, and each of its recorded requests is an old one or is at a node at or under the
node of an old soft label of the call (`Sub`); (2) every soft label behind it names the call of an old soft
label, at a node at or under the node of that label; (3) the body of the block of the bond of every open call
is the old body with ops in front, and each of these ops names only registers that stand strictly below the top
at no node of a recorded request and of a soft label of the call in the state behind. -/
theorem BondPos.step {s s' : GenSf TM} (h : BondPos s)
    (hso : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧ c'.ned = c.ned ∧
      ∀ q ∈ c'.req, q ∈ c.req ∨ ∃ l p, HoonMap.get s.sofp l = some p ∧ p.o = o ∧ Sub p.node q.2.2.1)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node)
    (hbl : ∀ o c', HoonMap.get s'.soft o = some c' → ∀ b', HoonMap.get s'.g.blocks o = some b' →
      ∃ b K, HoonMap.get s.g.blocks o = some b ∧ b'.body = K ++ b.body ∧
        ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op,
          (∀ q ∈ c'.req, q.2.2.1 ≠ 0 → ¬ BelowAt c'.ned 1 q.2.2.1 y) ∧
          ∀ l p, HoonMap.get s'.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c'.ned 1 p.node y) :
    BondPos s' := by
  intro o c' hc' b' hb' op hop y hy
  obtain ⟨c, hc, hned, hreq⟩ := hso o c' hc'
  obtain ⟨b, K, hb, hbody, hK⟩ := hbl o c' hc' b' hb'
  rw [hbody] at hop
  rcases List.mem_append.1 hop with hop | hop
  · exact hK op hop y hy
  · have h0 := h o c hc b hb op hop y hy
    have up : ∀ (l : Nat) (p : SoftPart) (m : Nat), HoonMap.get s.sofp l = some p → p.o = o → Sub p.node m →
        m ≠ 0 → ¬ BelowAt c.ned 1 m y := by
      intro l p m hp hpo hsub hm hbel
      rcases hsub with e | ⟨hp0, hu⟩
      · exact hm e
      · exact h0.2 l p hp hpo hp0
          (BelowAt.up c.ned 1 p.node m y (Nat.le_refl 1) (under_one_all _ (by omega)) hu hbel)
    refine ⟨fun q hq hq0 hbel => ?_, fun l' p' hp' ho' hn0 hbel => ?_⟩
    · rw [hned] at hbel
      rcases hreq q hq with hq' | ⟨l, p, hp, hpo, hsub⟩
      · exact h0.1 q hq' hq0 hbel
      · exact up l p _ hp hpo hsub hq0 hbel
    · rw [hned] at hbel
      obtain ⟨l, p, hp, hpo, hsub⟩ := hsp l' p' hp'
      exact up l p _ hp (by rw [← hpo]; exact ho') hsub hn0 hbel


/-- **Fact (F) of every recorded request from (BOND-POS) and (REQ-SHAPE)**: the field `rfree` of `S1Rest`
(`lemmas/Fin/FinAdapt.lean`) at a state of (BOND-POS). -/
theorem reqFree_of_bondPos {s : GenSf TM} (hB : BondPos s) (hS : ReqShAll s) :
    ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqFree s o e q := by
  intro o e he q hq bO hbO op hop x hx hxt
  have h := shape_triesAt e.sur e.b.less e.ned q.2.2.1 q.2.1 q.2.2.2 (hS o e he q hq).1 x hxt
  exact (hB o e he bO hbO op hop x hx).1 q hq h.1 h.2

end Formalization.SkaModel.RunSpec
