import lemmas.RunS.RunSoftTries
import lemmas.RunS.RunShapeStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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

variable {gul : Noun}

/-! ## 1. The shape -/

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

/-! ## 4. (ENT-SHAPE) at the state that `+run` hands back -/

/-- **THE THREE CLAUSES OF AN ENTRY ARE A THEOREM OF `+run`** (thirty-fourth run): in the state that `+run`
toward `%done` hands back, at every nomm of `Cls`, `mono` `|`, the need of every entry of `nex.laz` at a soft
label meets `EntR` ((ENT-SHAPE), (ENT-REG), (ENT-PATH) with (ENT-OFF)) at the part of its label, against the
need in the record of its call.  From the closure in the class of the round (`closesP`). -/
theorem run_entR (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → ∀ c, HoonMap.get s1.soft p.o = some c →
      EntR c.ned p.node e.sure.ned p.pre := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  intro e he p hp c hc'
  have hq : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := List.mem_map.2 ⟨e, he, rfl⟩
  exact (H.2.2.2 _ hq).2 p hp c hc'

/-- **(ENT-NORM) IS A THEOREM OF `+run`** (run 44, 2026-12-23): in the state that `+run` toward `%done` hands
back, at every nomm of `Cls`, `mono` `|`, the need of every entry of `nex.laz` at a soft label is normal (`NormT`:
no `%pair` and no `%both` of two `%none`s).  In fact of every entry, at a soft label or not: the clauses `norm`
and `normB` of the law (`Post`).  The text is FIN's (`reqNorm_s3` of `lemmas/Fin` takes it as `hEN`). -/
theorem run_entNorm (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → NormT e.sure.ned := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  intro e he p _
  exact (normT_iff _).2 ⟨normE_iff.1 H.2.1.norm.2 e he, H.2.1.normB.2 e he⟩

/-- **(ENT-SHAPE) IS A THEOREM OF `+run`**: in the state that `+run` toward `%done` hands back, at every nomm
of `Cls`, `mono` `|`, the need of every entry of `nex.laz` at a soft label is of (ENT-SHAPE) at the part of its
label, against the need in the record of its call.  The first clause of `run_entR`. -/
theorem run_entShape (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → ∀ c, HoonMap.get s1.soft p.o = some c →
      ShapeE c.ned p.node e.sure.ned p.pre :=
  fun e he p hp c hc' => (run_entR (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre e he p hp c hc').shape

/-- **Fact (C) of an ask of the whole need of an entry that `+run` hands back**: the request that asks for the
whole need of an entry of `nex.laz` at a soft label, at the part of the label, has (COVER) strict alone, and
the registers of its tries are registers of the callee's need. -/
theorem run_entCov (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → ∀ c, HoonMap.get s1.soft p.o = some c →
      (flattenNeed c.ned).Nodup → ∀ src,
      ReqCov c (src, e.sure.ned, p.node, p.pre) ∧
      ∀ x ∈ triesRegs (reqTops c.sur c.b.less (src, e.sure.ned, p.node, p.pre)), x ∈ flattenNeed c.ned := by
  intro e he p hp c hc' hnd src
  have hs := run_entShape (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre e he p hp c hc'
  have hnl := run_entNoLax (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre e he p hp
  exact ⟨shape_reqCov (q := (src, e.sure.ned, p.node, p.pre)) hs hnl hnd,
    shape_reqTries (q := (src, e.sure.ned, p.node, p.pre)) hs⟩

/-- **(REQ-SHAPE) IS A THEOREM OF `+run`**: in the state that `+run` toward `%done` hands back, at every nomm
of `Cls`, `mono` `|`, from a state whose recorded requests have it (the first state has no soft call), every
recorded request of every open call is of (ENT-SHAPE) against the need in the record of its call, at its node and
prefix, and holds no `%lax`.  From the (OWN) frame of the law (`Post.own.old`), in the class of the round. -/
theorem run_reqSh (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ReqShAll s0) : ReqShAll s1 := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  exact H.2.1.own.old.2.1.1 h0

/-- **(REQ-NORM) IS A THEOREM OF `+run`** (run 44, 2026-12-23): in the state that `+run` toward `%done` hands
back, at every nomm of `Cls`, `mono` `|`, from a state with no soft call, the need of every recorded request of
every open call is normal (`NormT`: no `%pair` and no `%both` of two `%none`s).  From the (OWN) frame of the law
(`Post.own.old`), whose second clause carries `ReqNorm` beside `ReqShAll`: a request is recorded only by the walks
of `+kern`, `+mede` and `+collapse-lazy-atom` (`WkS.rnorm`, `WkM.rnorm`), from the need of an entry of the goal's
need, normal by the clauses `norm` and `normB` of the law, through `+sure-require-look` (`sureRequireLook_norm`,
FIN's) and the halves of `+split-sure` (`halvesClosed_norm`).  The text is FIN's (`hRN`). -/
theorem run_reqNorm (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ∀ o, HoonMap.get s0.soft o = none) :
    ∀ o c, HoonMap.get s1.soft o = some c → ∀ q ∈ c.req, NormT q.2.1 := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  exact H.2.1.own.old.2.1.2 (fun o c hc' => by rw [h0 o] at hc'; cases hc')

/-- **(REQ-NODES) IS A THEOREM OF `+run`** (fact (N) of the recorded requests, with (LAB-REQ)): in the state
that `+run` toward `%done` hands back, at every nomm of `Cls`, `mono` `|`, from a state that has it (the first
state has no soft call), the nodes of the recorded requests of every open call are apart, and the node of every
soft label is apart from the node of every recorded request of its call.  From the (OWN) frame of the law. -/
theorem run_reqN (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ReqN s0) : ReqN s1 := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  exact H.2.1.own.old.2.2.1 h0

/-- A state with no soft call open has (REQ-SHAPE). -/
theorem ReqShAll.none {s : GenSf TM} (h : SoftNone s) : ReqShAll s :=
  fun o c hc => by rw [h o] at hc; cases hc

/-- **THE STRICT COVER IS A THEOREM OF `+run`** (fact (C) of every recorded request): in the state that `+run`
toward `%done` hands back, every recorded request of every open call has (COVER) strict of its parts alone
(`ReqCov`), and the registers of its tries are registers of the callee's need.  From (REQ-SHAPE) (`run_reqSh`),
`shape_reqCov` and (SHAPE) of the state (the callee's need names no register twice). -/
theorem run_reqCov (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ReqShAll s0) :
    ∀ o c, HoonMap.get s1.soft o = some c → ∀ q ∈ c.req,
      ReqCov c q ∧ ∀ x ∈ triesRegs (reqTops c.sur c.b.less q), x ∈ flattenNeed c.ned := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  intro o c hc' q hq
  have hs := H.2.1.own.old.2.1.1 h0 o c hc' q hq
  exact ⟨shape_reqCov hs.1 hs.2.1 (H.2.1.ok.dom.shape o c hc').nodup, shape_reqTries hs.1⟩

/-- **(REQ-PRE) IS A THEOREM OF `+run`** (the fact `RetPre.pre`; once the field `pre` of the finish track's `RetGap`): in the
state that `+run` toward `%done` hands back, the prefix of every recorded request of every open call is not 0
(at every node: `+soft-rel` never gives the prefix 0, `softRel_pre_ne`).  The third conjunct of (REQ-SHAPE). -/
theorem run_reqPre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ReqShAll s0) :
    ∀ o e, HoonMap.get s1.soft o = some e → ∀ q ∈ e.req, q.2.2.2 ≠ 0 :=
  fun o e he q hq =>
    (run_reqSh (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre h0 o e he q hq).2.2.1

/-- **(REQ-FITS) IS A THEOREM OF `+run`** (the fact `RetPre.fits`, word for word; once the field `fits` of the
finish track's `RetGap`): in the state that `+run` toward `%done` hands back, `+soft-fits` accepts every recorded request of
every open call against the axes of the callee's need.  The fourth conjunct of (REQ-SHAPE): the entry at a soft
label fits by its three clauses (`entR_softFits`), and the looks of a gate and the halves of `+mede` keep that
(`look_rec_fits`, `halvesClosed_fits`; the field `rfit` of the record walks). -/
theorem run_reqFits (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ReqShAll s0) :
    ∀ o e, HoonMap.get s1.soft o = some e → ∀ axs, softAxes e.ned 1 [] = some axs →
      ∀ q ∈ e.req, softFits axs q.2.2.1 q.2.2.2 q.2.1 1 = some true :=
  fun o e he axs hax q hq =>
    (run_reqSh (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre h0 o e he q hq).2.2.2 axs hax

/-- **(EPI-SHAPE) IS A THEOREM OF THE STATE INVARIANT** (run 45, 2026-12-23; the facts of the epilogue in `RetPre.k2`,
which were the field `epi` of the finish track's `RetGap` word for word until that structure went; at every state with `StOK`: so at the state that
`+run` hands back, and at the state behind `+coerce-lazy`, where the finish track has `PreR.ok`): the epilogue of
an open deferred `%mean` is a block without parameters that ends in a hop and whose last op is a `%hme`.  It is
the field `epi` of `CallShape` (`RunHop.lean`), born in `defer_soft` from the clause `front` of the two laws
toward `%next` of the bracket (`bracket_pre`: the block of the `%hme` holds no entry of the two goals, so it gets
ops only in front) and kept by every step: `+add-ops` puts in front, `+insert-hop` cuts a tagged block and the
epilogue has no tag (the field `etag`, the theorem below). -/
theorem StOK.epiShape {s : GenSf TM} (hok : StOK s) :
    ∀ o e, HoonMap.get s.soft o = some e → e.kin = 2 → ∀ ep body, e.aux = some (ep, body) →
      ∃ epi : Blob, HoonMap.get s.g.blocks ep = some epi ∧ epi.par = [] ∧ hopJmp epi.fin ≠ Option.none ∧
        epi.body.getLast?.map Pole.isHme = some true :=
  fun o e he hk ep body ha => (hok.dom.shape o e he).epi hk ep body ha

/-- **(EPI-TAG)**: the epilogue of an open deferred `%mean` has no tag, at every state with `StOK`. -/
theorem StOK.epiTag {s : GenSf TM} (hok : StOK s) :
    ∀ o e, HoonMap.get s.soft o = some e → e.kin = 2 → ∀ ep body, e.aux = some (ep, body) →
      HoonMap.get s.g.tags ep = none :=
  fun o e he hk ep body ha => (hok.dom.shape o e he).etag hk ep body ha

end Formalization.SkaModel.RunSpec
#print axioms Formalization.SkaModel.RunSpec.StOK.epiShape
#print axioms Formalization.SkaModel.RunSpec.StOK.epiTag
#print axioms Formalization.SkaModel.RunSpec.run_reqPre
#print axioms Formalization.SkaModel.RunSpec.run_reqFits
#print axioms Formalization.SkaModel.RunSpec.run_entNorm
#print axioms Formalization.SkaModel.RunSpec.run_reqNorm
