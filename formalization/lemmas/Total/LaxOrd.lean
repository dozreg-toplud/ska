import lemmas.RunS.RunLaxOrd

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The contract of `+lax-ord` on shapes (track TOT, run six, 2026-12-17)

`+lerf` (Hoon 4896) allocates ONE need of the product of a fork, of the shape `+lax-ord` gives from the union of
what the entries want (`+lazy-want`, `+uni-need-ord`) and from how the two branches hold their product
(`+lay-of`), and then meets the need of every entry from it (`+meet`, Hoon 4975).  `+meet` has crash sites that
depend on the two shapes alone: a `%none` or a `%both` on the left that is not `+movable`, and `+whole-into` at a
`%none` or a `%both`.  This file says, on shapes, that none of them is met:

* `MeetO l t`: `+meet` of the shape `t` from the shape `l` meets no such crash site (`+meet-lax` forks `t` into two
  needs of the same shape, so the shapes decide);
* `LeO t s`: the want `t` of one entry is inside the union `s`;
* `leO_uni`: both arguments of `+uni-need-ord` are inside its product, for shapes in normal form (`NormO`: no pair
  of two `%none`), and the product is in normal form;
* `laxOrd_meetO`: `LeO t s → MeetO (laxOrd s a b) t`, for every pair of lays.

Executed first (harness HT1, run T21 on the hand-built coverage set and the sets of H38, both modes): rows
`totLerfMeet`, `totLerfLe`, `totLerfNorm`, 0 false; and by enumeration of every shape of depth 2
(`scratch/total/lax/lax1.lean`).  The one law of track RN1 used here is `laxOrd_cases` (the unfolding of
`+lax-ord`), through `laxOrd_meetO` and `laxOrd_whole` only.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec (laxOrd_cases)

/-- (NORM) on a shape: no pair of two `%none` (`NoPNN` on a need). -/
def NormO : NeedOrd → Prop
  | NeedOrd.pair p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ NormO p ∧ NormO q
  | NeedOrd.both h t => NormO h ∧ NormO t
  | NeedOrd.lax h t => NormO h ∧ NormO t
  | _ => True

/-- `+whole-into` (Hoon 5050) of a need of this shape meets no crash site: no `%none` and no `%both` inside. -/
def WholeO : NeedOrd → Bool
  | NeedOrd.none => false
  | NeedOrd.both _ _ => false
  | NeedOrd.this => true
  | NeedOrd.pair p q => WholeO p && WholeO q
  | NeedOrd.lax h t => WholeO h && WholeO t

/-- The case of `+meet` at a pair `[p q]` on the left that is not movable, by the need on the right. -/
def PairO (mp mq : NeedOrd → Bool) (p q : NeedOrd) : NeedOrd → Bool
  | NeedOrd.this => WholeO p && WholeO q
  | NeedOrd.pair tp tq => mp tp && mq tq
  | NeedOrd.both th tt => WholeO p && WholeO q && mp th && mq tt
  | NeedOrd.lax th tt => mp th && mq tt
  | NeedOrd.none => true

/-- **`+meet` on shapes**: the need `t` is met from the need `l` without a crash site of `+meet`, `+meet-moves`
or `+whole-into`.  At a `%lax` on the left that is not movable `+meet-lax` meets `t` once from a register (never
a crash) and once from the pair of the parts. -/
def MeetO : NeedOrd → NeedOrd → Bool
  | NeedOrd.none, t => t == NeedOrd.none
  | NeedOrd.both _ _, t => t == NeedOrd.none
  | NeedOrd.this, _ => true
  | NeedOrd.pair p q, t => t == NeedOrd.none || movable (NeedOrd.pair p q) t || PairO (MeetO p) (MeetO q) p q t
  | NeedOrd.lax h tt, t => t == NeedOrd.none || movable (NeedOrd.lax h tt) t || movable (NeedOrd.pair h tt) t ||
      PairO (MeetO h) (MeetO tt) h tt t

/-- **The want of one entry is inside the union**: under a `%this` or a `%both` anything; under a pair a pair or
a `%lax`, part by part; under a `%lax` a `%lax`, part by part; under `%none` nothing. -/
def LeO : NeedOrd → NeedOrd → Prop
  | NeedOrd.none, _ => True
  | _, NeedOrd.this => True
  | _, NeedOrd.both _ _ => True
  | NeedOrd.pair tp tq, NeedOrd.pair sp sq => LeO tp sp ∧ LeO tq sq
  | NeedOrd.lax tp tq, NeedOrd.pair sp sq => LeO tp sp ∧ LeO tq sq
  | NeedOrd.lax tp tq, NeedOrd.lax sp sq => LeO tp sp ∧ LeO tq sq
  | _, _ => False

@[simp] theorem leO_none (s : NeedOrd) : LeO NeedOrd.none s := by cases s <;> simp [LeO]
@[simp] theorem leO_this (t : NeedOrd) : LeO t NeedOrd.this := by cases t <;> simp [LeO]
@[simp] theorem leO_both (t h u : NeedOrd) : LeO t (NeedOrd.both h u) := by cases t <;> simp [LeO]

theorem leO_refl : ∀ t : NeedOrd, LeO t t
  | NeedOrd.none => by simp
  | NeedOrd.this => by simp
  | NeedOrd.both _ _ => by simp
  | NeedOrd.pair p q => by simp only [LeO]; exact ⟨leO_refl p, leO_refl q⟩
  | NeedOrd.lax p q => by simp only [LeO]; exact ⟨leO_refl p, leO_refl q⟩

theorem leO_of_none {t : NeedOrd} (h : LeO t NeedOrd.none) : t = NeedOrd.none := by
  cases t <;> simp [LeO] at h ⊢

theorem leO_trans : ∀ {u a t : NeedOrd}, LeO t a → LeO a u → LeO t u
  | NeedOrd.this, _, _, _, _ => by simp
  | NeedOrd.both _ _, _, _, _, _ => by simp
  | NeedOrd.none, a, t, h1, h2 => by
    have := leO_of_none h2; subst this
    have := leO_of_none h1; subst this
    simp
  | NeedOrd.pair up uq, a, t, h1, h2 => by
    cases a with
    | none => have := leO_of_none h1; subst this; simp
    | this => simp [LeO] at h2
    | both _ _ => simp [LeO] at h2
    | pair ap aq =>
      simp only [LeO] at h2
      cases t with
      | none => simp
      | this => simp [LeO] at h1
      | both _ _ => simp [LeO] at h1
      | pair tp tq => simp only [LeO] at h1 ⊢; exact ⟨leO_trans h1.1 h2.1, leO_trans h1.2 h2.2⟩
      | lax tp tq => simp only [LeO] at h1 ⊢; exact ⟨leO_trans h1.1 h2.1, leO_trans h1.2 h2.2⟩
    | lax ap aq =>
      simp only [LeO] at h2
      cases t with
      | none => simp
      | this => simp [LeO] at h1
      | both _ _ => simp [LeO] at h1
      | pair tp tq => simp [LeO] at h1
      | lax tp tq => simp only [LeO] at h1 ⊢; exact ⟨leO_trans h1.1 h2.1, leO_trans h1.2 h2.2⟩
  | NeedOrd.lax up uq, a, t, h1, h2 => by
    cases a with
    | none => have := leO_of_none h1; subst this; simp
    | this => simp [LeO] at h2
    | both _ _ => simp [LeO] at h2
    | pair ap aq => simp [LeO] at h2
    | lax ap aq =>
      simp only [LeO] at h2
      cases t with
      | none => simp
      | this => simp [LeO] at h1
      | both _ _ => simp [LeO] at h1
      | pair tp tq => simp [LeO] at h1
      | lax tp tq => simp only [LeO] at h1 ⊢; exact ⟨leO_trans h1.1 h2.1, leO_trans h1.2 h2.2⟩

/-! ## `+uni-need-ord` -/

theorem normO_consOrd {x y : NeedOrd} (hx : NormO x) (hy : NormO y) : NormO (consOrd x y) := by
  unfold consOrd
  split
  · trivial
  · rename_i h; exact ⟨h, hx, hy⟩

theorem normO_uniBoth {x y : NeedOrd} (hx : NormO x) (hy : NormO y) : NormO (uniBoth x y) := by
  unfold uniBoth consOrd
  split <;> rename_i h
  · split at h
    · cases h
    · cases h; exact ⟨hx, hy⟩
  · trivial

theorem leO_uniBoth (t x y : NeedOrd) : LeO t (uniBoth x y) := by
  unfold uniBoth
  split <;> simp

/-- A pair in normal form under the pair that `+cons-need` makes of two unions. -/
theorem leO_cons_pair {p q x y : NeedOrd} (hn : ¬(p = NeedOrd.none ∧ q = NeedOrd.none)) (hp : LeO p x)
    (hq : LeO q y) : consOrd x y = NeedOrd.pair x y := by
  unfold consOrd
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact hn ⟨leO_of_none hp, leO_of_none hq⟩

theorem uni_none_l (w : NeedOrd) : uniOrd NeedOrd.none w = w := by cases w <;> rw [uniOrd] <;> simp

theorem uni_none_r (w : NeedOrd) : uniOrd w NeedOrd.none = w := by cases w <;> rw [uniOrd] <;> simp

/-- **Both arguments of `+uni-need-ord` are inside its product**, which is in normal form, for arguments in
normal form; in both orders (the `%lax` cases of the Hoon swap the arguments). -/
theorem leO_uni : ∀ (a w : NeedOrd), NormO a → NormO w →
    (LeO a (uniOrd a w) ∧ LeO w (uniOrd a w) ∧ NormO (uniOrd a w)) ∧
    (LeO a (uniOrd w a) ∧ LeO w (uniOrd w a) ∧ NormO (uniOrd w a)) := by
  intro a
  induction a with
  | none =>
    intro w _ hw
    rw [uni_none_l, uni_none_r]; exact ⟨⟨leO_none _, leO_refl _, hw⟩, leO_none _, leO_refl _, hw⟩
  | this =>
    intro w _ hw
    cases w with
    | none => rw [uni_none_l, uni_none_r]; simp [NormO]
    | this => rw [uniOrd]; simp [NormO]
    | pair p q => rw [uniOrd, uniOrd]; simp only [NormO] at hw; simp [NormO, hw.2.1, hw.2.2]
    | both h t => rw [uniOrd, uniOrd]; simp only [NormO] at hw; simp [NormO, hw.1, hw.2]
    | lax h t => rw [uniOrd, uniOrd]; simp [NormO]
  | both h t ihh iht =>
    intro w ha hw
    simp only [NormO] at ha
    cases w with
    | none => rw [uni_none_l, uni_none_r]; simp [NormO, ha.1, ha.2]
    | this => rw [uniOrd, uniOrd]; simp [NormO, ha.1, ha.2]
    | pair p q =>
      rw [uniOrd, uniOrd]; simp only [NormO] at hw
      simp only [reduceCtorEq, if_false]
      exact ⟨⟨leO_uniBoth _ _ _, leO_uniBoth _ _ _, normO_uniBoth
        ((ihh p ha.1 hw.2.1).1.2.2) ((iht q ha.2 hw.2.2).1.2.2)⟩,
        leO_uniBoth _ _ _, leO_uniBoth _ _ _, normO_uniBoth
        ((ihh p ha.1 hw.2.1).2.2.2) ((iht q ha.2 hw.2.2).2.2.2)⟩
    | both h' t' =>
      simp only [NormO] at hw
      have n1 := (ihh h' ha.1 hw.1)
      have n2 := (iht t' ha.2 hw.2)
      rw [uniOrd, uniOrd]
      refine ⟨?_, ?_⟩
      · split
        · simp [NormO, ha.1, ha.2]
        · exact ⟨leO_uniBoth _ _ _, leO_uniBoth _ _ _, normO_uniBoth n1.1.2.2 n2.1.2.2⟩
      · split
        · simp [NormO, hw.1, hw.2]
        · exact ⟨leO_uniBoth _ _ _, leO_uniBoth _ _ _, normO_uniBoth n1.2.2.2 n2.2.2.2⟩
    | lax h' t' => rw [uniOrd, uniOrd]; simp [NormO, ha.1, ha.2]
  | pair p q ihp ihq =>
    intro w ha hw
    simp only [NormO] at ha
    cases w with
    | none => rw [uni_none_l, uni_none_r]; simp [NormO, ha, leO_refl]
    | this => rw [uniOrd, uniOrd]; simp [NormO, ha.2.1, ha.2.2]
    | both h t =>
      simp only [NormO] at hw
      rw [uniOrd, uniOrd]
      simp only [reduceCtorEq, if_false]
      exact ⟨⟨leO_uniBoth _ _ _, leO_uniBoth _ _ _, normO_uniBoth (ihp h ha.2.1 hw.1).1.2.2 (ihq t ha.2.2 hw.2).1.2.2⟩,
        leO_uniBoth _ _ _, leO_uniBoth _ _ _, normO_uniBoth (ihp h ha.2.1 hw.1).2.2.2 (ihq t ha.2.2 hw.2).2.2.2⟩
    | pair p' q' =>
      simp only [NormO] at hw
      have n1 := ihp p' ha.2.1 hw.2.1
      have n2 := ihq q' ha.2.2 hw.2.2
      rw [uniOrd, uniOrd]
      refine ⟨?_, ?_⟩
      · split
        · exact ⟨leO_refl _, by rename_i e; rw [e]; exact leO_refl _, ⟨ha.1, ha.2.1, ha.2.2⟩⟩
        · show LeO _ (consOrd _ _) ∧ LeO _ (consOrd _ _) ∧ NormO (consOrd _ _)
          rw [leO_cons_pair ha.1 n1.1.1 n2.1.1]
          exact ⟨⟨n1.1.1, n2.1.1⟩, ⟨n1.1.2.1, n2.1.2.1⟩,
            fun hh => ha.1 ⟨leO_of_none (hh.1 ▸ n1.1.1), leO_of_none (hh.2 ▸ n2.1.1)⟩, n1.1.2.2, n2.1.2.2⟩
      · split
        · exact ⟨by rename_i e; rw [e]; exact leO_refl _, leO_refl _, ⟨hw.1, hw.2.1, hw.2.2⟩⟩
        · show LeO _ (consOrd _ _) ∧ LeO _ (consOrd _ _) ∧ NormO (consOrd _ _)
          rw [leO_cons_pair ha.1 n1.2.1 n2.2.1]
          exact ⟨⟨n1.2.1, n2.2.1⟩, ⟨n1.2.2.1, n2.2.2.1⟩,
            fun hh => ha.1 ⟨leO_of_none (hh.1 ▸ n1.2.1), leO_of_none (hh.2 ▸ n2.2.1)⟩, n1.2.2.2, n2.2.2.2⟩
    | lax h t =>
      simp only [NormO] at hw
      have n1 := ihp h ha.2.1 hw.1
      have n2 := ihq t ha.2.2 hw.2
      rw [uniOrd, uniOrd]
      simp only [reduceCtorEq, if_false]
      rw [leO_cons_pair ha.1 n1.2.1 n2.2.1]
      have hN : NormO (NeedOrd.pair (uniOrd h p) (uniOrd t q)) :=
        ⟨fun hh => ha.1 ⟨leO_of_none (hh.1 ▸ n1.2.1), leO_of_none (hh.2 ▸ n2.2.1)⟩, n1.2.2.2, n2.2.2.2⟩
      exact ⟨⟨⟨n1.2.1, n2.2.1⟩, ⟨n1.2.2.1, n2.2.2.1⟩, hN⟩, ⟨n1.2.1, n2.2.1⟩, ⟨n1.2.2.1, n2.2.2.1⟩, hN⟩
  | lax h t ihh iht =>
    intro w ha hw
    simp only [NormO] at ha
    cases w with
    | none => rw [uni_none_l, uni_none_r]; simp [NormO, ha, leO_refl]
    | this => rw [uniOrd, uniOrd]; simp [NormO]
    | both h' t' => simp only [NormO] at hw; rw [uniOrd, uniOrd]; simp [NormO, hw.1, hw.2]
    | pair p q =>
      simp only [NormO] at hw
      have n1 := ihh p ha.1 hw.2.1
      have n2 := iht q ha.2 hw.2.2
      rw [uniOrd, uniOrd]
      simp only [reduceCtorEq, if_false]
      rw [leO_cons_pair hw.1 n1.1.2.1 n2.1.2.1]
      have hN : NormO (NeedOrd.pair (uniOrd h p) (uniOrd t q)) :=
        ⟨fun hh => hw.1 ⟨leO_of_none (hh.1 ▸ n1.1.2.1), leO_of_none (hh.2 ▸ n2.1.2.1)⟩, n1.1.2.2, n2.1.2.2⟩
      exact ⟨⟨⟨n1.1.1, n2.1.1⟩, ⟨n1.1.2.1, n2.1.2.1⟩, hN⟩, ⟨n1.1.1, n2.1.1⟩, ⟨n1.1.2.1, n2.1.2.1⟩, hN⟩
    | lax h' t' =>
      simp only [NormO] at hw
      have n1 := ihh h' ha.1 hw.1
      have n2 := iht t' ha.2 hw.2
      rw [uniOrd, uniOrd]
      refine ⟨?_, ?_⟩
      · split
        · exact ⟨leO_refl _, by rename_i e; rw [e]; exact leO_refl _, ⟨ha.1, ha.2⟩⟩
        · exact ⟨⟨n1.1.1, n2.1.1⟩, ⟨n1.1.2.1, n2.1.2.1⟩, n1.1.2.2, n2.1.2.2⟩
      · split
        · exact ⟨by rename_i e; rw [e]; exact leO_refl _, leO_refl _, ⟨hw.1, hw.2⟩⟩
        · exact ⟨⟨n1.2.1, n2.2.1⟩, ⟨n1.2.2.1, n2.2.2.1⟩, n1.2.2.2, n2.2.2.2⟩

/-- `+uni-need-ord` is monotone for the order: what is inside the left argument is inside the product. -/
theorem leO_uni_left {t a w : NeedOrd} (ha : NormO a) (hw : NormO w) (h : LeO t a) : LeO t (uniOrd a w) :=
  leO_trans h (leO_uni a w ha hw).1.1

theorem normO_uni {a w : NeedOrd} (ha : NormO a) (hw : NormO w) : NormO (uniOrd a w) := (leO_uni a w ha hw).1.2.2

/-! ## `+look-ord` keeps the normal form -/

theorem normO_halves {new : NeedOrd} (h : NormO new) : NormO (ordHalves new).1 ∧ NormO (ordHalves new).2 := by
  cases new <;> simp only [ordHalves, NormO] at h ⊢ <;> first | exact ⟨trivial, trivial⟩ | exact h | exact h.2

theorem normO_rebuild (new : NeedOrd) {x : NeedOrd} (h : NormO x) : NormO (ordRebuild new x) := by
  cases new <;> simp only [ordRebuild] <;> first | exact h | (cases x <;> simp only [NormO] at h ⊢ <;>
    first | trivial | exact h.2 | exact h)

theorem normO_sureLook (axe : Nat) (new : NeedOrd) (h : NormO new) : NormO (sureLook axe new) := by
  rw [sureLook]
  split
  · split
    · trivial
    · exact h
  · rename_i hx
    have hh := normO_halves h
    refine normO_rebuild new ?_
    split
    · exact normO_consOrd (normO_sureLook (mas axe) _ hh.1) hh.2
    · exact normO_consOrd hh.1 (normO_sureLook (mas axe) _ hh.2)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem normO_lookFold : ∀ (l : List Nat) (ned w : NeedOrd), l.foldlM lookStep ned = some w → NormO ned → NormO w
  | [], ned, w, h, hn => by
    rw [List.foldlM_nil] at h; cases h; exact hn
  | axe :: rest, ned, w, h, hn => by
    rw [List.foldlM_cons] at h
    cases e : lookStep ned axe with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      refine normO_lookFold rest x w h ?_
      unfold lookStep at e
      split at e
      · cases e; exact hn
      · split at e
        · cases e
        · cases e; exact normO_sureLook axe ned hn

theorem normO_lookOrd {S : Type} [HoonSet S] {ned w : NeedOrd} {lok : S} (h : lookOrd ned lok = some w)
    (hn : NormO ned) : NormO w := normO_lookFold _ ned w h hn

/-! ## `+lax-ord` -/

/-- A shape that wants the noun whole. -/
def IsWhole (s : NeedOrd) : Prop := s = NeedOrd.this ∨ ∃ h t, s = NeedOrd.both h t

theorem isWhole_uni_this (x : NeedOrd) : IsWhole (uniOrd x NeedOrd.this) := by
  cases x <;> rw [uniOrd] <;> simp [IsWhole]

theorem laxSh_whole {s : NeedOrd} (h : IsWhole s) : IsWhole (laxSh s) := by
  rcases h with rfl | ⟨h, t, rfl⟩ <;> simp only [laxSh] <;> exact isWhole_uni_this _

theorem laxSt_whole {s : NeedOrd} (h : IsWhole s) : IsWhole (laxSt s) := by
  rcases h with rfl | ⟨h, t, rfl⟩ <;> simp only [laxSt] <;> exact isWhole_uni_this _

/-- `+lax-ord` gives `%none` only for `%none`. -/
theorem laxOrd_ne_none {s : NeedOrd} (a b : Lay) (hn : s ≠ NeedOrd.none) : laxOrd s a b ≠ NeedOrd.none := by
  by_cases ht : s = NeedOrd.this
  · rw [laxOrd]; simp only [dif_neg hn, dif_pos ht, ite_self]; simp
  obtain ⟨L, hL⟩ : ∃ L, L = laxOrd s a b := ⟨_, rfl⟩
  rw [← hL]
  rw [laxOrd] at hL
  simp only [dif_neg hn, dif_neg ht] at hL
  generalize ha' : (if a = Lay.x then b else a) = a' at hL
  generalize hb' : (if b = Lay.x then a' else b) = b' at hL
  by_cases h1 : a' = Lay.x
  · rw [if_pos h1] at hL; rw [hL]; simp
  rw [if_neg h1] at hL
  by_cases h2 : a' = Lay.w ∧ b' = Lay.w
  · rw [if_pos h2] at hL; rw [hL]; simp
  rw [if_neg h2] at hL
  cases a' with
  | cell ha ta =>
    cases b' with
    | cell hb tb =>
      have hL' : L = if Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) = NeedOrd.none
          then NeedOrd.this else Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) := hL
      by_cases hc : Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) = NeedOrd.none
      · rw [if_pos hc] at hL'; rw [hL']; simp
      · rw [if_neg hc] at hL'; rw [hL']; exact hc
    | w => rw [hL]; simp
    | p => rw [hL]; simp
    | x => rw [hL]; simp
  | w => rw [hL]; simp
  | p => rw [hL]; simp
  | x => exact absurd rfl h1

theorem size_pos (s : NeedOrd) : 0 < s.size := by cases s <;> simp [NeedOrd.size]

/-- Of a shape that wants the noun whole `+lax-ord` gives a need with no `%none` and no `%both` inside. -/
theorem laxOrd_whole : ∀ (n : Nat) (s : NeedOrd) (a b : Lay), s.size ≤ n → IsWhole s → WholeO (laxOrd s a b) = true
  | 0, s, _, _, hn, _ => by have := size_pos s; omega
  | n + 1, s, a, b, hn, hw => by
    have hs : s ≠ NeedOrd.none := by rcases hw with rfl | ⟨h, t, rfl⟩ <;> simp
    rcases laxOrd_cases s a b with h | h | ⟨ha, ta, hb, tb, -, -, z1, z2, h⟩ | ⟨a', b', -, -, -, -, z1, z2, h⟩
    · exact absurd h (laxOrd_ne_none a b hs)
    · rw [h]; rfl
    · rw [h]; simp only [WholeO, Bool.and_eq_true]
      exact ⟨laxOrd_whole n _ _ _ (by omega) (laxSh_whole hw), laxOrd_whole n _ _ _ (by omega) (laxSt_whole hw)⟩
    · rw [h]; simp only [WholeO, Bool.and_eq_true]
      exact ⟨laxOrd_whole n _ _ _ (by omega) (laxSh_whole hw), laxOrd_whole n _ _ _ (by omega) (laxSt_whole hw)⟩

/-- From a need with no `%none` and no `%both` inside every need is met. -/
theorem meetO_of_whole : ∀ (l t : NeedOrd), WholeO l = true → MeetO l t = true
  | NeedOrd.none, _, h => by simp [WholeO] at h
  | NeedOrd.both _ _, _, h => by simp [WholeO] at h
  | NeedOrd.this, _, _ => rfl
  | NeedOrd.pair p q, t, h => by
    simp only [WholeO, Bool.and_eq_true] at h
    cases t <;> simp [MeetO, PairO, h.1, h.2, meetO_of_whole p _ h.1, meetO_of_whole q _ h.2]
  | NeedOrd.lax p q, t, h => by
    simp only [WholeO, Bool.and_eq_true] at h
    cases t <;> simp [MeetO, PairO, h.1, h.2, meetO_of_whole p _ h.1, meetO_of_whole q _ h.2]

/-- **The contract of `+lax-ord`**: a need inside the union `s` is met from the need `+lax-ord` gives for `s`,
whatever the lays of the two branches. -/
theorem laxOrd_meetO : ∀ (n : Nat) (s : NeedOrd) (a b : Lay) (t : NeedOrd), s.size ≤ n → LeO t s →
    MeetO (laxOrd s a b) t = true
  | 0, s, _, _, _, hn, _ => by have := size_pos s; omega
  | n + 1, s, a, b, t, hn, hle => by
    cases s with
    | none =>
      have := leO_of_none hle; subst this
      rw [laxOrd]; simp [MeetO]
    | this => exact meetO_of_whole _ _ (laxOrd_whole _ _ a b (Nat.le_refl _) (Or.inl rfl))
    | both h u => exact meetO_of_whole _ _ (laxOrd_whole _ _ a b (Nat.le_refl _) (Or.inr ⟨h, u, rfl⟩))
    | pair sp sq =>
      have e1 : laxSh (NeedOrd.pair sp sq) = sp := rfl
      have e2 : laxSt (NeedOrd.pair sp sq) = sq := rfl
      rcases laxOrd_cases (NeedOrd.pair sp sq) a b with h | h | ⟨ha, ta, hb, tb, -, -, z1, z2, h⟩ |
        ⟨a', b', -, -, -, -, z1, z2, h⟩
      · exact absurd h (laxOrd_ne_none a b (by simp))
      · rw [h]; rfl
      · rw [h, e1, e2]; rw [e1] at z1; rw [e2] at z2
        cases t with
        | none => simp [MeetO]
        | this => simp [LeO] at hle
        | both _ _ => simp [LeO] at hle
        | pair tp tq =>
          simp only [LeO] at hle
          simp [MeetO, PairO, laxOrd_meetO n sp ha hb tp (by omega) hle.1, laxOrd_meetO n sq ta tb tq (by omega) hle.2]
        | lax tp tq =>
          simp only [LeO] at hle
          simp [MeetO, PairO, laxOrd_meetO n sp ha hb tp (by omega) hle.1, laxOrd_meetO n sq ta tb tq (by omega) hle.2]
      · rw [h, e1, e2]; rw [e1] at z1; rw [e2] at z2
        cases t with
        | none => simp [MeetO]
        | this => simp [LeO] at hle
        | both _ _ => simp [LeO] at hle
        | pair tp tq =>
          simp only [LeO] at hle
          simp [MeetO, PairO, laxOrd_meetO n sp _ _ tp (by omega) hle.1, laxOrd_meetO n sq _ _ tq (by omega) hle.2]
        | lax tp tq =>
          simp only [LeO] at hle
          simp [MeetO, PairO, laxOrd_meetO n sp _ _ tp (by omega) hle.1, laxOrd_meetO n sq _ _ tq (by omega) hle.2]
    | lax sp sq =>
      have e1 : laxSh (NeedOrd.lax sp sq) = sp := rfl
      have e2 : laxSt (NeedOrd.lax sp sq) = sq := rfl
      rcases laxOrd_cases (NeedOrd.lax sp sq) a b with h | h | ⟨ha, ta, hb, tb, -, -, z1, z2, h⟩ |
        ⟨a', b', -, -, -, -, z1, z2, h⟩
      · exact absurd h (laxOrd_ne_none a b (by simp))
      · rw [h]; rfl
      · rw [h, e1, e2]; rw [e1] at z1; rw [e2] at z2
        cases t with
        | none => simp [MeetO]
        | this => simp [LeO] at hle
        | both _ _ => simp [LeO] at hle
        | pair tp tq => simp [LeO] at hle
        | lax tp tq =>
          simp only [LeO] at hle
          simp [MeetO, PairO, laxOrd_meetO n sp ha hb tp (by omega) hle.1, laxOrd_meetO n sq ta tb tq (by omega) hle.2]
      · rw [h, e1, e2]; rw [e1] at z1; rw [e2] at z2
        cases t with
        | none => simp [MeetO]
        | this => simp [LeO] at hle
        | both _ _ => simp [LeO] at hle
        | pair tp tq => simp [LeO] at hle
        | lax tp tq =>
          simp only [LeO] at hle
          simp [MeetO, PairO, laxOrd_meetO n sp _ _ tp (by omega) hle.1, laxOrd_meetO n sq _ _ tq (by omega) hle.2]

/-- A shape in normal form that asks something allocates: `+need-ord-alloc-regs` crashes at a pair or a `%both`
of two `%none` only, and `+lax-ord` makes neither. -/
def AllocO : NeedOrd → Prop
  | NeedOrd.pair p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ AllocO p ∧ AllocO q
  | NeedOrd.both _ _ => False
  | NeedOrd.lax h t => AllocO h ∧ AllocO t
  | _ => True

theorem laxOrd_alloc : ∀ (n : Nat) (s : NeedOrd) (a b : Lay), s.size ≤ n → AllocO (laxOrd s a b)
  | 0, s, _, _, hn => by have := size_pos s; omega
  | n + 1, s, a, b, hn => by
    rcases laxOrd_cases s a b with h | h | ⟨ha, ta, hb, tb, -, -, z1, z2, h⟩ | ⟨a', b', -, -, -, -, z1, z2, h⟩
    · rw [h]; trivial
    · rw [h]; trivial
    · have hne : laxOrd s a b ≠ NeedOrd.none := by rw [h]; simp
      have hs : s ≠ NeedOrd.none := fun e => hne (by rw [e, laxOrd]; simp)
      by_cases ht : s = NeedOrd.this
      · exfalso; rw [ht, laxOrd] at h; simp at h
      rw [h]
      refine ⟨fun hh => ?_, laxOrd_alloc n _ _ _ (by omega), laxOrd_alloc n _ _ _ (by omega)⟩
      -- the pair is what `+cons-need` gave, which is `%none` for two `%none`
      have key : laxOrd s a b ≠ NeedOrd.pair NeedOrd.none NeedOrd.none := by
        obtain ⟨L, hL⟩ : ∃ L, L = laxOrd s a b := ⟨_, rfl⟩
        rw [← hL]
        rw [laxOrd] at hL
        simp only [dif_neg hs, dif_neg ht] at hL
        generalize ha' : (if a = Lay.x then b else a) = a' at hL
        generalize hb' : (if b = Lay.x then a' else b) = b' at hL
        by_cases h1 : a' = Lay.x
        · rw [if_pos h1] at hL; rw [hL]; simp
        rw [if_neg h1] at hL
        by_cases h2 : a' = Lay.w ∧ b' = Lay.w
        · rw [if_pos h2] at hL; rw [hL]; simp
        rw [if_neg h2] at hL
        cases a' with
        | cell ha ta =>
          cases b' with
          | cell hb tb =>
            have hL' : L = if Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) = NeedOrd.none
                then NeedOrd.this else Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) := hL
            by_cases hc : Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) = NeedOrd.none
            · rw [if_pos hc] at hL'; rw [hL']; simp
            · rw [if_neg hc] at hL'; rw [hL']
              unfold Compiler.consOrd at hc ⊢
              split
              · simp
              · rename_i hx; intro e; injection e with e1 e2; exact hx ⟨e1, e2⟩
          | w => rw [hL]; simp
          | p => rw [hL]; simp
          | x => rw [hL]; simp
        | w => rw [hL]; simp
        | p => rw [hL]; simp
        | x => exact absurd rfl h1
      exact key (by rw [h, hh.1, hh.2])
    · rw [h]; exact ⟨laxOrd_alloc n _ _ _ (by omega), laxOrd_alloc n _ _ _ (by omega)⟩

end Formalization.SkaModel.Total
