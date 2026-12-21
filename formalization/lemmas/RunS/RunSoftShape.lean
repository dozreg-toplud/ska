import lemmas.RunS.RunSoftTries

/-! # (ENT-SHAPE): the strict cover of a request from the shape of its need (track RN1, thirty-third run, Fable 5.2, 2026-12-21)

The strict cover (`coverAtS`, in `ReqCov` of `RunSoftTries.lean`, in `TriesAt` and in `CallOK.tries`) was a
hypothesis with rows.  This file gives it FROM ONE FACT of the need of a request, which is a fact of the need
of an entry at a soft label before it is asked for:

**(ENT-SHAPE)**: the part of the need at the prefix of the label is the callee's need at the node of the
label, or that need with its top decorated: a `%this r` where the callee needs nothing (what `+must` puts
there, or the half of a split register), a `%both r h t` where the callee has the pair `h t`.  Below a leaf of
the callee's need the callee needs nothing.

1. `RootR`, `ShapeAt` (the need at a node, walked from an axis of the callee's need), `ShapeE` (the need of an
   entry or of a request at a part `node`, `pre`: the way along the prefix first).
2. `coverAtS_off`, `tries_inner`, `cover_root`, `cover_at`.
3. **`shape_cov`, `shape_reqCov`: (ENT-SHAPE) gives the strict cover of the parts of the request alone**, the
   fact (C) that an ask owes (`reqsAll_softAsk`).  `shape_tries`: every register of the need of a try of the
   request is a register of the callee's need.
4. The halves: `ShapeE.halves`: the two halves of a need at the parts that `+soft-cut`, `+soft-split` and the
   steps of `sure-loop` give them (`softHalves`).

Executed first: harness H64 (`relink/h64`), rows `uGEntShape`, `uNEntShape` (every entry at a soft label of the
needs in flight and of the need handed back, at every sub-run), `s7ReqShape` (every recorded request of the
state behind a sub-run). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. The shape -/

/-- The need `e` is the need `n`, or `n` with its top decorated. -/
def RootR (n e : Need) : Prop :=
  e = n ∨ (n = Need.none ∧ ∃ r, e = Need.this r) ∨ ∃ h t r, n = Need.pair h t ∧ e = Need.both r h t

theorem RootR.refl (n : Need) : RootR n n := Or.inl rfl

/-- **The need `e` at the node `node` against the callee's need**, walked from the axis `a` where the callee's
need is `cn`: at the node `RootR`; below a leaf of the callee's need, `RootR` of `%none`. -/
def ShapeAt : Need → Nat → Nat → Need → Prop
  | Need.pair h t, a, node, e => (node = a ∧ RootR (Need.pair h t) e) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ ShapeAt h (2 * a) node e) ∨
        (under (2 * a + 1) node ∧ ShapeAt t (2 * a + 1) node e)))
  | Need.both r h t, a, node, e => (node = a ∧ RootR (Need.both r h t) e) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ ShapeAt h (2 * a) node e) ∨
        (under (2 * a + 1) node ∧ ShapeAt t (2 * a + 1) node e)))
  | Need.none, a, node, e => (node = a ∧ RootR Need.none e) ∨ (node ≠ a ∧ RootR Need.none e)
  | Need.this r, a, node, e => (node = a ∧ RootR (Need.this r) e) ∨ (node ≠ a ∧ RootR Need.none e)
  | Need.lax g r h t, a, node, e => (node = a ∧ RootR (Need.lax g r h t) e) ∨ (node ≠ a ∧ RootR Need.none e)

/-- **(ENT-SHAPE)** of a need `e` at the part (`node`, `pre`) of a callee whose need is `cn`: along the prefix
to the node, then `ShapeAt` from the axis 1.  It says nothing when the node is 0 (none of the callee's) and
when the prefix is 0.  Where the way along the prefix ends at a leaf of the need (`+soft-cut` hands on nothing
then) the callee needs nothing at the node: the halves of the leaf, when it is split down to the node, are a
`%this` or nothing.  Executed: harness H65, rows `uGEntShapeL`, `uNEntShapeL`, `s7ReqShapeL`. -/
def ShapeE (cn : Need) (node : Nat) : Need → Nat → Prop
  | Need.pair h t, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.pair h t)) ∨
      (pre ≠ 1 ∧ ((cap pre = 2 ∧ ShapeE cn node h (mas pre)) ∨ (cap pre ≠ 2 ∧ ShapeE cn node t (mas pre))))
  | Need.both r h t, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.both r h t)) ∨
      (pre ≠ 1 ∧ ((cap pre = 2 ∧ ShapeE cn node h (mas pre)) ∨ (cap pre ≠ 2 ∧ ShapeE cn node t (mas pre))))
  | Need.none, pre => node = 0 ∨ pre = 0 ∨ ShapeAt cn 1 node Need.none
  | Need.this r, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.this r)) ∨
      (pre ≠ 1 ∧ ShapeAt cn 1 node Need.none)
  | Need.lax g r h t, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.lax g r h t)) ∨
      (pre ≠ 1 ∧ ShapeAt cn 1 node Need.none)

theorem RootR.inner {n e : Need} (h : RootR n e) : ∀ x ∈ innerRegs e, x ∈ flattenNeed n := by
  rcases h with rfl | ⟨_, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact inner_sub e
  · intro x hx; cases hx
  · intro x hx; exact hx

/-- A register strictly below the top of a need of (ENT-SHAPE) is a register of the callee's need. -/
theorem ShapeAt.inner : ∀ (cn : Need) (a node : Nat) (e : Need), ShapeAt cn a node e →
    ∀ x ∈ innerRegs e, x ∈ flattenNeed cn
  | Need.pair h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact hr.inner x hx
    · exact List.mem_append_left _ (ShapeAt.inner h _ _ _ h1 x hx)
    · exact List.mem_append_right _ (ShapeAt.inner t _ _ _ h1 x hx)
  | Need.both r h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, ⟨_, h1⟩ | ⟨_, h1⟩⟩
    · exact hr.inner x hx
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ShapeAt.inner h _ _ _ h1 x hx))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ShapeAt.inner t _ _ _ h1 x hx))
  | Need.none, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact hr.inner x hx
  | Need.this r, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩
    · exact hr.inner x hx
    · cases hr.inner x hx
  | Need.lax g r h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩
    · exact hr.inner x hx
    · cases hr.inner x hx

/-! ## 2. The cover at a node -/

theorem lookup_none_of {L : List (Nat × Need)} {a : Nat} (h : ∀ p ∈ L, p.1 ≠ a) : L.lookup a = none := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨b, t⟩ := p
    have hb : b ≠ a := h (b, t) List.mem_cons_self
    have e : (a == b) = false := by
      cases hab : a == b with
      | false => rfl
      | true => exact absurd (beq_iff_eq.1 hab).symm hb
    rw [List.lookup_cons, e]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem coversS_refl : ∀ (n : Need), noLax n = true → coversS n n = true
  | Need.none, _ => rfl
  | Need.this r, _ => by simp [coversS]
  | Need.both r _ _, _ => by simp [coversS]
  | Need.pair h t, hl => by
    simp only [noLax, Bool.and_eq_true] at hl
    simp only [coversS, Bool.and_eq_true]
    exact ⟨coversS_refl h hl.1, coversS_refl t hl.2⟩
  | Need.lax _ _ _ _, hl => by simp [noLax] at hl

/-- **(COVER) off the parts**: a need none of whose registers is in `d`, at an axis that holds the node of no
part of `L`. -/
theorem coverAtS_off (L : List (Nat × Need)) (d : List Nat) : ∀ (n : Need) (a : Nat), 1 ≤ a →
    (∀ p ∈ L, ¬ under a p.1) → (∀ r ∈ flattenNeed n, r ∉ d) → coverAtS L d n a = true
  | Need.none, a, _, hL, _ => by
    rw [coverAtS_eq, lookup_none_of (fun p hp e => hL p hp (e ▸ under_refl a))]
  | Need.lax _ _ _ _, a, _, hL, _ => by
    rw [coverAtS_eq, lookup_none_of (fun p hp e => hL p hp (e ▸ under_refl a))]
  | Need.this r, a, _, hL, hd => by
    rw [coverAtS_eq, lookup_none_of (fun p hp e => hL p hp (e ▸ under_refl a))]
    have := hd r (by simp [flattenNeed])
    simpa using this
  | Need.both r _ _, a, _, hL, hd => by
    rw [coverAtS_eq, lookup_none_of (fun p hp e => hL p hp (e ▸ under_refl a))]
    have := hd r (by simp [flattenNeed])
    simpa using this
  | Need.pair h t, a, ha, hL, hd => by
    rw [coverAtS_eq, lookup_none_of (fun p hp e => hL p hp (e ▸ under_refl a))]
    show (coverAtS L d h (Hoon.pegF a 2) && coverAtS L d t (Hoon.pegF a 3)) = true
    rw [pegF_2, pegF_3, Bool.and_eq_true]
    exact ⟨coverAtS_off L d h (2 * a) (by omega)
        (fun p hp hu => hL p hp (under_of_child ha (i := 0) (by omega) hu))
        (fun r hr => hd r (List.mem_append_left _ hr)),
      coverAtS_off L d t (2 * a + 1) (by omega)
        (fun p hp hu => hL p hp (under_of_child ha (i := 1) (by omega) hu))
        (fun r hr => hd r (List.mem_append_right _ hr))⟩

/-- **A register of the need of a try of the parts of a need at a node is strictly below the top of the
need.** -/
theorem tries_inner (sur : NeedOrd) (k : Sock) (e : Need) (a : Nat) :
    ∀ x ∈ triesRegs (cutTops sur k e a 1), x ∈ innerRegs e := by
  intro x hx
  obtain ⟨p, hp, n, hn, hxn⟩ := mem_triesRegs.1 hx
  cases e with
  | none => rw [cutTops] at hp; cases hp
  | lax g r h t => rw [cutTops] at hp; cases hp
  | this r =>
    rw [cutTops] at hp
    by_cases htop : a ≠ 0 ∧ (1 : Nat) = 1
    · rw [if_pos htop] at hp
      rw [List.mem_singleton.1 hp] at hn
      cases hn
    · rw [if_neg htop] at hp; cases hp
  | pair h t =>
    rw [cutTops] at hp
    by_cases htop : a ≠ 0 ∧ (1 : Nat) = 1 ∧ sureAt a sur k = some false
    · rw [if_pos htop] at hp
      rw [List.mem_singleton.1 hp] at hn
      cases hn
      exact hxn
    · rw [if_neg htop] at hp
      have hx2 := tryNeed_sub hn x hxn
      rcases List.mem_append.1 hp with h1 | h1
      · exact List.mem_append_left _ (cutTops_regs sur k h _ _ p h1 x hx2)
      · exact List.mem_append_right _ (cutTops_regs sur k t _ _ p h1 x hx2)
  | both r h t =>
    rw [cutTops] at hp
    by_cases htop : a ≠ 0 ∧ (1 : Nat) = 1 ∧ sureAt a sur k = some false
    · rw [if_pos htop] at hp
      rw [List.mem_singleton.1 hp] at hn
      cases hn
      exact hxn
    · rw [if_neg htop] at hp
      have hx2 := tryNeed_sub hn x hxn
      rcases List.mem_append.1 hp with h1 | h1
      · exact List.mem_append_left _ (cutTops_regs sur k h _ _ p h1 x hx2)
      · exact List.mem_append_right _ (cutTops_regs sur k t _ _ p h1 x hx2)

/-- The parts of the halves of a cell at a node that is no 0, when the cell is not handed on whole. -/
theorem halves_one {a : Nat} (ha : a ≠ 0) :
    (softHalves a 1).getD ((0, 1), (0, 1)) = ((2 * a, 1), (2 * a + 1, 1)) := by
  simp [softHalves, ha, pegF_2, pegF_3]

/-- **(COVER) of the two halves together**, from (COVER) of each half alone. -/
theorem cover_kids (sur : NeedOrd) (k : Sock) (h t : Need) (a : Nat) (ha : 1 ≤ a)
    (hnd : (flattenNeed h ++ flattenNeed t).Nodup)
    (ch : coverAtS (cutTops sur k h (2 * a) 1).reverse (triesRegs (cutTops sur k h (2 * a) 1)) h (2 * a) = true)
    (ct : coverAtS (cutTops sur k t (2 * a + 1) 1).reverse (triesRegs (cutTops sur k t (2 * a + 1) 1)) t
      (2 * a + 1) = true) :
    ((cutTops sur k h (2 * a) 1 ++ cutTops sur k t (2 * a + 1) 1).reverse.lookup a = none) ∧
    coverAtS (cutTops sur k h (2 * a) 1 ++ cutTops sur k t (2 * a + 1) 1).reverse
      (triesRegs (cutTops sur k h (2 * a) 1 ++ cutTops sur k t (2 * a + 1) 1)) h (2 * a) = true ∧
    coverAtS (cutTops sur k h (2 * a) 1 ++ cutTops sur k t (2 * a + 1) 1).reverse
      (triesRegs (cutTops sur k h (2 * a) 1 ++ cutTops sur k t (2 * a + 1) 1)) t (2 * a + 1) = true := by
  obtain ⟨_, _, hdis⟩ := List.nodup_append.1 hnd
  have uh := ((cutTops_under sur k h (2 * a) 1).2 (by omega)).1
  have ut := ((cutTops_under sur k t (2 * a + 1) 1).2 (by omega)).1
  refine ⟨lookup_none_of (fun p hp e => ?_), ?_, ?_⟩
  · rcases List.mem_append.1 (List.mem_reverse.1 hp) with h1 | h1
    · have := under_le (uh p h1); omega
    · have := under_le (ut p h1); omega
  · rw [List.reverse_append, triesRegs_append]
    refine coverAtS_app _ _ _ _ h (2 * a) ch (coverAtS_off _ _ h (2 * a) (by omega) (fun p hp hu => ?_)
      (fun r hr hd => ?_))
    · have := under_sib ha p.1 (i := 0) (j := 1) (by omega) (by omega) hu (ut p (List.mem_reverse.1 hp))
      omega
    · exact hdis r hr r (inner_sub t r (tries_inner sur k t _ r hd)) rfl
  · rw [List.reverse_append, triesRegs_append]
    refine coverAtS_app _ _ _ _ t (2 * a + 1) (coverAtS_off _ _ t (2 * a + 1) (by omega) (fun p hp hu => ?_)
      (fun r hr hd => ?_)) ct
    · have := under_sib ha p.1 (i := 0) (j := 1) (by omega) (by omega) (uh p (List.mem_reverse.1 hp)) hu
      omega
    · exact hdis r (inner_sub h r (tries_inner sur k h _ r hd)) r hr rfl

/-- **(COVER) at the node itself**: the parts of a need that is the callee's need at the node, or that with its
top decorated, cover the callee's need there. -/
theorem cover_root (sur : NeedOrd) (k : Sock) : ∀ (e n : Need) (a : Nat), 1 ≤ a → RootR n e → noLax e = true →
    (flattenNeed n).Nodup →
    coverAtS (cutTops sur k e a 1).reverse (triesRegs (cutTops sur k e a 1)) n a = true
  | Need.none, n, a, _, hr, _, _ => by
    rcases hr with rfl | ⟨_, r, e⟩ | ⟨h, t, r, _, e⟩
    · rw [cutTops]; exact coverAtS_nil _ _
    · cases e
    · cases e
  | Need.lax _ _ _ _, n, a, _, _, hl, _ => by simp [noLax] at hl
  | Need.this r, n, a, ha, hr, _, _ => by
    have htop : a ≠ 0 ∧ (1 : Nat) = 1 := ⟨by omega, rfl⟩
    rw [cutTops, if_pos htop, coverAtS_eq]
    have hl : ([(a, Need.this r)] : List (Nat × Need)).reverse.lookup a = some (Need.this r) := by
      simp
    rw [hl]
    rcases hr with rfl | ⟨rfl, _⟩ | ⟨h, t, r', _, e⟩
    · simp [coversS]
    · rfl
    · cases e
  | Need.pair h t, n, a, ha, hr, hl, hnd => by
    have hn : n = Need.pair h t := by
      rcases hr with e | ⟨_, r, e⟩ | ⟨h', t', r, _, e⟩
      · exact e.symm
      · cases e
      · cases e
    subst hn
    simp only [noLax, Bool.and_eq_true] at hl
    have hnd' : (flattenNeed h ++ flattenNeed t).Nodup := hnd
    obtain ⟨nh, nt, _⟩ := List.nodup_append.1 hnd'
    by_cases htop : a ≠ 0 ∧ (1 : Nat) = 1 ∧ sureAt a sur k = some false
    · rw [cutTops, if_pos htop, coverAtS_eq]
      have hk : ([(a, Need.pair h t)] : List (Nat × Need)).reverse.lookup a = some (Need.pair h t) := by
        simp
      rw [hk]
      exact coversS_refl (Need.pair h t) (by simp [noLax, hl.1, hl.2])
    · rw [cutTops, if_neg htop, halves_one (by omega)]
      obtain ⟨k0, k1, k2⟩ := cover_kids sur k h t a ha hnd'
        (cover_root sur k h h (2 * a) (by omega) (RootR.refl h) hl.1 nh)
        (cover_root sur k t t (2 * a + 1) (by omega) (RootR.refl t) hl.2 nt)
      rw [coverAtS_eq, k0]
      show (coverAtS _ _ h (Hoon.pegF a 2) && coverAtS _ _ t (Hoon.pegF a 3)) = true
      rw [pegF_2, pegF_3, Bool.and_eq_true]
      exact ⟨k1, k2⟩
  | Need.both r h t, n, a, ha, hr, hl, hnd => by
    simp only [noLax, Bool.and_eq_true] at hl
    have hkids : (flattenNeed h ++ flattenNeed t).Nodup := by
      rcases hr with e | ⟨_, r', e⟩ | ⟨h', t', r', e1, e2⟩
      · subst e
        exact (List.nodup_cons.1 hnd).2
      · cases e
      · cases e2
        subst e1
        exact hnd
    obtain ⟨nh, nt, _⟩ := List.nodup_append.1 hkids
    by_cases htop : a ≠ 0 ∧ (1 : Nat) = 1 ∧ sureAt a sur k = some false
    · rw [cutTops, if_pos htop, coverAtS_eq]
      have hk : ([(a, Need.both r h t)] : List (Nat × Need)).reverse.lookup a = some (Need.both r h t) := by
        simp
      rw [hk]
      rcases hr with e | ⟨_, r', e⟩ | ⟨h', t', r', e1, e2⟩
      · subst e; simp [coversS]
      · cases e
      · cases e2
        subst e1
        simp only [coversS, Bool.and_eq_true]
        exact ⟨coversS_refl h hl.1, coversS_refl t hl.2⟩
    · rw [cutTops, if_neg htop, halves_one (by omega)]
      obtain ⟨k0, k1, k2⟩ := cover_kids sur k h t a ha hkids
        (cover_root sur k h h (2 * a) (by omega) (RootR.refl h) hl.1 nh)
        (cover_root sur k t t (2 * a + 1) (by omega) (RootR.refl t) hl.2 nt)
      rw [coverAtS_eq, k0]
      rcases hr with e | ⟨_, r', e⟩ | ⟨h', t', r', e1, e2⟩
      · subst e
        have hr' : r ∉ flattenNeed h ++ flattenNeed t := (List.nodup_cons.1 hnd).1
        have : r ∉ triesRegs (cutTops sur k h (2 * a) 1 ++ cutTops sur k t (2 * a + 1) 1) := by
          rw [triesRegs_append]
          intro hm
          rcases List.mem_append.1 hm with h1 | h1
          · exact hr' (List.mem_append_left _ (inner_sub h r (tries_inner sur k h _ r h1)))
          · exact hr' (List.mem_append_right _ (inner_sub t r (tries_inner sur k t _ r h1)))
        simpa using this
      · cases e
      · cases e2
        subst e1
        show (coverAtS _ _ h (Hoon.pegF a 2) && coverAtS _ _ t (Hoon.pegF a 3)) = true
        rw [pegF_2, pegF_3, Bool.and_eq_true]
        exact ⟨k1, k2⟩

/-- The parts of a `%this` at a node. -/
theorem triesRegs_this (sur : NeedOrd) (k : Sock) (r a : Nat) :
    triesRegs (cutTops sur k (Need.this r) a 1) = [] := by
  rw [cutTops]
  by_cases htop : a ≠ 0 ∧ (1 : Nat) = 1
  · rw [if_pos htop]; rfl
  · rw [if_neg htop]; rfl

/-- (COVER) of a leaf of the callee's need by the parts of a need that asks nothing of the callee's below it. -/
theorem cover_leaf (sur : NeedOrd) (k : Sock) {cn e : Need} {a node : Nat} (hne : node ≠ a)
    (hc : cn = Need.none ∨ (∃ r, cn = Need.this r) ∨ ∃ g r h t, cn = Need.lax g r h t)
    (hr : RootR Need.none e) :
    coverAtS (cutTops sur k e node 1).reverse (triesRegs (cutTops sur k e node 1)) cn a = true := by
  rcases hr with rfl | ⟨_, r, rfl⟩ | ⟨h, t, r, e1, _⟩
  · rw [cutTops]; exact coverAtS_nil _ _
  · rw [triesRegs_this, coverAtS_eq, lookup_none_of (fun p hp e => by
      rw [cutTops] at hp
      by_cases htop : node ≠ 0 ∧ (1 : Nat) = 1
      · rw [if_pos htop] at hp
        rw [List.mem_singleton.1 (List.mem_reverse.1 hp)] at e
        exact hne e
      · rw [if_neg htop] at hp; cases hp)]
    rcases hc with rfl | ⟨r', rfl⟩ | ⟨g, r', h, t, rfl⟩ <;> rfl
  · cases e1

/-- **(COVER) from the shape at a node**: the parts of a need of `ShapeAt`, walked from the axis `a`, cover the
callee's need at `a`. -/
theorem cover_at (sur : NeedOrd) (k : Sock) : ∀ (cn : Need) (a node : Nat) (e : Need), 1 ≤ a →
    ShapeAt cn a node e → noLax e = true → (flattenNeed cn).Nodup →
    coverAtS (cutTops sur k e node 1).reverse (triesRegs (cutTops sur k e node 1)) cn a = true
  | Need.none, a, node, e, ha, hs, hl, hnd => by
    rw [ShapeAt] at hs
    rcases hs with ⟨rfl, hr⟩ | ⟨hne, hr⟩
    · exact cover_root sur k e _ _ ha hr hl hnd
    · exact cover_leaf sur k hne (Or.inl rfl) hr
  | Need.this r, a, node, e, ha, hs, hl, hnd => by
    rw [ShapeAt] at hs
    rcases hs with ⟨rfl, hr⟩ | ⟨hne, hr⟩
    · exact cover_root sur k e _ _ ha hr hl hnd
    · exact cover_leaf sur k hne (Or.inr (Or.inl ⟨r, rfl⟩)) hr
  | Need.lax g r h t, a, node, e, ha, hs, hl, hnd => by
    rw [ShapeAt] at hs
    rcases hs with ⟨rfl, hr⟩ | ⟨hne, hr⟩
    · exact cover_root sur k e _ _ ha hr hl hnd
    · exact cover_leaf sur k hne (Or.inr (Or.inr ⟨g, r, h, t, rfl⟩)) hr
  | Need.pair h t, a, node, e, ha, hs, hl, hnd => by
    rw [ShapeAt] at hs
    have hnd' : (flattenNeed h ++ flattenNeed t).Nodup := hnd
    obtain ⟨nh, nt, hdis⟩ := List.nodup_append.1 hnd'
    rcases hs with ⟨rfl, hr⟩ | ⟨hne, hs⟩
    · exact cover_root sur k e _ _ ha hr hl hnd
    · have hn1 : 1 ≤ node := by
        rcases hs with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (have := under_le hu; omega)
      have uL := ((cutTops_under sur k e node 1).2 hn1).1
      have hlook : (cutTops sur k e node 1).reverse.lookup a = none := lookup_none_of (fun p hp ep => by
        have h1 := under_le (uL p (List.mem_reverse.1 hp))
        rcases hs with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (have := under_le hu; omega))
      rw [coverAtS_eq, hlook]
      show (coverAtS _ _ h (Hoon.pegF a 2) && coverAtS _ _ t (Hoon.pegF a 3)) = true
      rw [pegF_2, pegF_3, Bool.and_eq_true]
      rcases hs with ⟨hu, hs⟩ | ⟨hu, hs⟩
      · refine ⟨cover_at sur k h (2 * a) node e (by omega) hs hl nh,
          coverAtS_off _ _ t (2 * a + 1) (by omega) (fun p hp hu2 => ?_) (fun r hr hd => ?_)⟩
        · have := under_sib ha p.1 (i := 0) (j := 1) (by omega) (by omega)
            (under_trans hu (uL p (List.mem_reverse.1 hp))) hu2
          omega
        · exact hdis r (ShapeAt.inner h _ _ _ hs r (tries_inner sur k e _ r hd)) r hr rfl
      · refine ⟨coverAtS_off _ _ h (2 * a) (by omega) (fun p hp hu2 => ?_) (fun r hr hd => ?_),
          cover_at sur k t (2 * a + 1) node e (by omega) hs hl nt⟩
        · have := under_sib ha p.1 (i := 0) (j := 1) (by omega) (by omega) hu2
            (under_trans hu (uL p (List.mem_reverse.1 hp)))
          omega
        · exact hdis r hr r (ShapeAt.inner t _ _ _ hs r (tries_inner sur k e _ r hd)) rfl
  | Need.both r h t, a, node, e, ha, hs, hl, hnd => by
    rw [ShapeAt] at hs
    rcases hs with ⟨rfl, hr⟩ | ⟨hne, hs⟩
    · exact cover_root sur k e _ _ ha hr hl hnd
    · have hn1 : 1 ≤ node := by
        rcases hs with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (have := under_le hu; omega)
      have uL := ((cutTops_under sur k e node 1).2 hn1).1
      have hlook : (cutTops sur k e node 1).reverse.lookup a = none := lookup_none_of (fun p hp ep => by
        have h1 := under_le (uL p (List.mem_reverse.1 hp))
        rcases hs with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (have := under_le hu; omega))
      rw [coverAtS_eq, hlook]
      have hr' : r ∉ flattenNeed h ++ flattenNeed t := (List.nodup_cons.1 hnd).1
      have : r ∉ triesRegs (cutTops sur k e node 1) := fun hd => by
        have hi := tries_inner sur k e _ r hd
        rcases hs with ⟨_, hs⟩ | ⟨_, hs⟩
        · exact hr' (List.mem_append_left _ (ShapeAt.inner h _ _ _ hs r hi))
        · exact hr' (List.mem_append_right _ (ShapeAt.inner t _ _ _ hs r hi))
      simpa using this

/-! ## 3. The cover of a request -/

theorem cutTops_zero (sur : NeedOrd) (k : Sock) (e : Need) (pre : Nat) : cutTops sur k e 0 pre = [] :=
  (cutTops_under sur k e 0 pre).1 rfl

/-- The halves of a cell whose part has a prefix. -/
theorem halves_pre {node pre : Nat} (hn : node ≠ 0) (h0 : pre ≠ 0) (h1 : pre ≠ 1) :
    (softHalves node pre).getD ((0, 1), (0, 1)) =
      if cap pre = 2 then ((node, mas pre), (0, 1)) else ((0, 1), (node, mas pre)) := by
  simp only [softHalves, if_neg hn, if_neg h1, if_neg h0]
  split <;> rfl

theorem halves_zero {node : Nat} (hn : node ≠ 0) : (softHalves node 0).getD ((0, 1), (0, 1)) = ((0, 1), (0, 1)) := by
  simp [softHalves, hn]

/-- The parts of a cell whose part has a prefix are the parts of the half on the way. -/
theorem cutTops_pre (sur : NeedOrd) (k : Sock) (h t : Need) {node pre : Nat} (hn : node ≠ 0) (h1 : pre ≠ 1) :
    cutTops sur k h ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 ++
      cutTops sur k t ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 =
      if pre = 0 then [] else if cap pre = 2 then cutTops sur k h node (mas pre) else cutTops sur k t node (mas pre) := by
  by_cases h0 : pre = 0
  · subst h0
    rw [halves_zero hn, if_pos rfl]
    show cutTops sur k h 0 1 ++ cutTops sur k t 0 1 = []
    rw [cutTops_zero, cutTops_zero]; rfl
  · rw [halves_pre hn h0 h1, if_neg h0]
    by_cases hc : cap pre = 2
    · rw [if_pos hc, if_pos hc]
      show cutTops sur k h node (mas pre) ++ cutTops sur k t 0 1 = _
      rw [cutTops_zero, List.append_nil]
    · rw [if_neg hc, if_neg hc]
      show cutTops sur k h 0 1 ++ cutTops sur k t node (mas pre) = _
      rw [cutTops_zero, List.nil_append]

/-- **(ENT-SHAPE) gives the strict cover**: the parts of a need of `ShapeE` at (`node`, `pre`), alone, cover the
callee's need. -/
theorem shape_cov (sur : NeedOrd) (k : Sock) (cn : Need) (node : Nat) (hnd : (flattenNeed cn).Nodup) :
    ∀ (e : Need) (pre : Nat), ShapeE cn node e pre → noLax e = true →
    coverAtS (cutTops sur k e node pre).reverse (triesRegs (cutTops sur k e node pre)) cn 1 = true
  | Need.none, pre, _, _ => by rw [cutTops]; exact coverAtS_nil _ _
  | Need.lax _ _ _ _, pre, _, hl => by simp [noLax] at hl
  | Need.this r, pre, hs, hl => by
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, _⟩
    · rw [cutTops_zero]; exact coverAtS_nil _ _
    · rw [cutTops, if_neg (fun hc => by cases hc.2)]; exact coverAtS_nil _ _
    · exact cover_at sur k cn 1 node _ (Nat.le_refl 1) hs hl hnd
    · rw [cutTops, if_neg (fun hc => h1 hc.2)]; exact coverAtS_nil _ _
  | Need.pair h t, pre, hs, hl => by
    rw [ShapeE] at hs
    have hl' := hl
    simp only [noLax, Bool.and_eq_true] at hl'
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · rw [cutTops_zero]; exact coverAtS_nil _ _
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero]; exact coverAtS_nil _ _
      · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl]
        exact coverAtS_nil _ _
    · exact cover_at sur k cn 1 node _ (Nat.le_refl 1) hs hl hnd
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero]; exact coverAtS_nil _ _
      · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1]
        by_cases h0 : pre = 0
        · rw [if_pos h0]; exact coverAtS_nil _ _
        · rw [if_neg h0]
          rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
          · rw [if_pos hc]; exact shape_cov sur k cn node hnd h (mas pre) hs hl'.1
          · rw [if_neg hc]; exact shape_cov sur k cn node hnd t (mas pre) hs hl'.2
  | Need.both r h t, pre, hs, hl => by
    rw [ShapeE] at hs
    have hl' := hl
    simp only [noLax, Bool.and_eq_true] at hl'
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · rw [cutTops_zero]; exact coverAtS_nil _ _
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero]; exact coverAtS_nil _ _
      · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl]
        exact coverAtS_nil _ _
    · exact cover_at sur k cn 1 node _ (Nat.le_refl 1) hs hl hnd
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero]; exact coverAtS_nil _ _
      · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1]
        by_cases h0 : pre = 0
        · rw [if_pos h0]; exact coverAtS_nil _ _
        · rw [if_neg h0]
          rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
          · rw [if_pos hc]; exact shape_cov sur k cn node hnd h (mas pre) hs hl'.1
          · rw [if_neg hc]; exact shape_cov sur k cn node hnd t (mas pre) hs hl'.2

/-- **Every register of the need of a try of a need of (ENT-SHAPE) is a register of the callee's need.** -/
theorem shape_tries (sur : NeedOrd) (k : Sock) (cn : Need) (node : Nat) :
    ∀ (e : Need) (pre : Nat), ShapeE cn node e pre →
    ∀ x ∈ triesRegs (cutTops sur k e node pre), x ∈ flattenNeed cn
  | Need.none, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.lax _ _ _ _, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.this r, pre, _, x, hx => by
    by_cases h1 : pre = 1
    · subst h1; rw [triesRegs_this] at hx; cases hx
    · rw [cutTops, if_neg (fun hc => h1 hc.2)] at hx; cases hx
  | Need.pair h t, pre, hs, x, hx => by
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · rw [cutTops_zero] at hx; cases hx
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero] at hx; cases hx
      · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
        cases hx
    · exact ShapeAt.inner cn 1 node _ hs x (tries_inner sur k _ _ x hx)
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero] at hx; cases hx
      · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
        by_cases h0 : pre = 0
        · rw [if_pos h0] at hx; cases hx
        · rw [if_neg h0] at hx
          rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
          · rw [if_pos hc] at hx; exact shape_tries sur k cn node h (mas pre) hs x hx
          · rw [if_neg hc] at hx; exact shape_tries sur k cn node t (mas pre) hs x hx
  | Need.both r h t, pre, hs, x, hx => by
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · rw [cutTops_zero] at hx; cases hx
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero] at hx; cases hx
      · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
        cases hx
    · exact ShapeAt.inner cn 1 node _ hs x (tries_inner sur k _ _ x hx)
    · by_cases hn : node = 0
      · subst hn; rw [cutTops_zero] at hx; cases hx
      · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
        by_cases h0 : pre = 0
        · rw [if_pos h0] at hx; cases hx
        · rw [if_neg h0] at hx
          rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
          · rw [if_pos hc] at hx; exact shape_tries sur k cn node h (mas pre) hs x hx
          · rw [if_neg hc] at hx; exact shape_tries sur k cn node t (mas pre) hs x hx

/-- **(C) of an ask from (ENT-SHAPE)**: the request `q` of a need of `ShapeE` at its part, with no `%lax`,
has the strict cover of its parts alone (`ReqCov` of `RunSoftTries.lean`), when the callee's need names no
register twice (`CallShape.nodup`). -/
theorem shape_reqCov {c : SoftCall} {q : Nat × Need × Nat × Nat} (hs : ShapeE c.ned q.2.2.1 q.2.1 q.2.2.2)
    (hl : noLax q.2.1 = true) (hnd : (flattenNeed c.ned).Nodup) : ReqCov c q :=
  shape_cov c.sur c.b.less c.ned q.2.2.1 hnd q.2.1 q.2.2.2 hs hl

/-- **The registers of the tries of a request of (ENT-SHAPE) are registers of the callee's need.** -/
theorem shape_reqTries {c : SoftCall} {q : Nat × Need × Nat × Nat} (hs : ShapeE c.ned q.2.2.1 q.2.1 q.2.2.2) :
    ∀ x ∈ triesRegs (reqTops c.sur c.b.less q), x ∈ flattenNeed c.ned :=
  shape_tries c.sur c.b.less c.ned q.2.2.1 q.2.1 q.2.2.2 hs

/-! ## 4. The halves of a need of (ENT-SHAPE)

`+soft-split` hands the halves of the need of an entry on at the parts `descend (node, pre) i` (`softMake_half`
of `RunSoftGate.lean`), the halves being those of `+split-need` (`SplitN`): a half of a `%both` goes through
`+must`, which decorates its top.  `sure-loop` of `+coerce-lazy` and `+soft-cut` go down the same way. -/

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

theorem ShapeE.zero (cn : Need) (e : Need) (pre : Nat) : ShapeE cn 0 e pre := by
  cases e <;> (rw [ShapeE]; exact Or.inl rfl)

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

/-- **(ENT-SHAPE) of the need of the noun that holds the noun at `ax`** (`+from-sure`, `+need-from`), at the
prefix grown by `ax` (`+soft-from`, `+soft-make`). -/
theorem ShapeE.from {cn : Need} {node : Nat} {e : Need} {pre : Nat} (hpre : 1 ≤ pre) (hs : ShapeE cn node e pre) :
    ∀ (ax : Nat), 1 ≤ ax → ShapeE cn node (fromPath e ax) (Hoon.pegF ax pre) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1
      rw [zfromPath_one, zpeg_left pre hpre]; exact hs
    · have h2 : 2 ≤ ax := by omega
      obtain ⟨c1, c2⟩ := capmas_zpeg ax h2 pre hpre
      have hge := zpeg_ge ax pre hpre
      have IH := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      rw [zfromPath_step e h2]
      by_cases hc : cap ax = 2
      · rw [if_pos hc, ShapeE]
        exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl ⟨by rw [c1]; exact hc, by rw [c2]; exact IH⟩⟩))
      · rw [if_neg hc, ShapeE]
        exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by rw [c1]; exact hc, by rw [c2]; exact IH⟩⟩))

end Formalization.SkaModel.RunSpec
