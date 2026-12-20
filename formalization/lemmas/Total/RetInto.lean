import lemmas.Total.RetCons
import lemmas.RunS.RunSoftInto

/-! # `+into` at mono `|` keeps the clauses (track TOT, run seven, 2026-12-20)

The twin of `RetSplit.lean` for the arm of the case `%10`.  `+into` (Hoon 6410) takes the need of the edited noun
apart into the need of the new part (the donor) and the need of the noun that is edited (the recipient), at an
axis that is not 0 ((N10-AXIS)).

* The need: `intoLoop_retRR` (the loop of `+into-need` returns at a block), `intoLoop_law` (what it leaves: the
  siblings of the way, the registers counted, normal forms, no `%lax`), `intoSure_keeps`.
* The looks: `intoLok_ret` under (LOOK0); `softLook_under` ((SOFT-SANE) of the donor's part).
* The entries: `softIntoLoop_sharp` (the two crash sites of the loop of `+soft-into` are not reached: the need
  of the edited noun is `rollSibs` of the siblings, so it is `%none` or a pair on the way), `intoEntS_sharp`
  (twin of `splitEntS_sharp`), and `intoLS_keeps` (twin of `splitLS_keeps`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The need: the loop returns -/

/-- `+must-at` returns at a block. -/
theorem mustAt_retRR {h : Need} {o : Nat} {g : Gen TM} (hb : Blk g o) :
    RetR (mustAt o h : CM TM (Nat × Need)) g := by
  cases h with
  | lax g0 r h1 t1 =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    refine Ret.bind (addOps_retRR (hb.keep k1.keep) _) fun _ g2 k2 => ?_
    exact Ret.pure (k1.trans k2)
  | none =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    exact Ret.pure k1
  | this r => exact Ret.pure (KeepsR.refl g)
  | both r p q => exact Ret.pure (KeepsR.refl g)
  | pair p q =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    exact Ret.pure k1

/-- **The loop of `+into-need` returns** at a block. -/
theorem intoLoop_retRR (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g : Gen TM), Blk g o → RetR (intoLoop o axe ned tack ops : CM TM (Need × Need)) g := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned tack ops g hb
    rw [intoLoop]
    by_cases h1 : axe ≤ 1
    · rw [dif_pos h1]
      refine Ret.bind (addOps_retRR hb ops) fun _ g1 k1 => ?_
      exact Ret.pure k1
    · rw [dif_neg h1]
      have hm := mas_lt axe (by omega)
      cases ned with
      | none => exact ih _ hm _ _ _ g hb
      | this r =>
        refine Ret.bind (re_retN g) fun l g1 ⟨k1, _, _⟩ => ?_
        refine Ret.bind (re_retN g1) fun r' g2 ⟨k2, _, _⟩ => ?_
        exact (ih _ hm _ _ _ g2 ((hb.keep k1.keep).keep k2.keep)).mono fun _ _ k => (k1.trans k2).trans k
      | pair p q => exact ih _ hm _ _ _ g hb
      | both r hh t =>
        refine Ret.bind (mustAt_retRR hb) fun l g1 k1 => ?_
        refine Ret.bind (mustAt_retRR (hb.keep k1.keep)) fun r' g2 k2 => ?_
        exact (ih _ hm _ _ _ g2 ((hb.keep k1.keep).keep k2.keep)).mono fun _ _ k => (k1.trans k2).trans k
      | lax gg r hh t => exact ih _ hm _ _ _ g hb

/-- **`+into-need` returns** at a block, at an axis that is not 0. -/
theorem intoNeed_retRR {axe : Nat} {ned : Need} {o : Nat} {g : Gen TM} (ha : axe ≠ 0) (hb : Blk g o) :
    RetR (intoNeed axe ned o : CM TM (Need × Need)) g := by
  unfold intoNeed
  rw [if_neg ha]
  by_cases h1 : axe = 1
  · rw [if_pos h1]; exact Ret.pure (KeepsR.refl g)
  · rw [if_neg h1]; exact intoLoop_retRR o axe ned [] [] g hb

/-! ## The need: what the loop leaves -/

/-- The registers of the siblings of a way. -/
def tackRegs (sibs : List (Bool × Need)) : List Nat := sibs.flatMap fun e => flattenNeed e.2

/-- The siblings of the way to the axis, top down: each with the side that the way took. -/
def Follows : Nat → List (Bool × Need) → Prop
  | axe, [] => axe ≤ 1
  | axe, x :: rest => 2 ≤ axe ∧ x.1 = decide (cap axe = 2) ∧ Follows (mas axe) rest

theorem noLax_consNeed (a b : Need) : noLax (consNeed a b) = (noLax a && noLax b) := by
  unfold consNeed
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h, h.1, h.2]; rfl
  · rw [if_neg h]; rfl

theorem count_rollSibs (x : Nat) : ∀ sibs : List (Bool × Need),
    (flattenNeed (rollSibs sibs)).count x = (tackRegs sibs).count x
  | [] => rfl
  | (h, off) :: rest => by
    have ih := count_rollSibs x rest
    unfold tackRegs at ih ⊢
    show (flattenNeed (Comp.side h (rollSibs rest) off)).count x = _
    unfold Comp.side
    cases h
    · rw [if_neg (by simp), flatten_consNeed, List.count_append, List.flatMap_cons, List.count_append, ih]
    · rw [if_pos rfl, flatten_consNeed, List.count_append, List.flatMap_cons, List.count_append, ih]
      exact Nat.add_comm _ _

theorem noPNN_rollSibs : ∀ sibs : List (Bool × Need), (∀ x ∈ sibs, NoPNN x.2) → NoPNN (rollSibs sibs)
  | [], _ => trivial
  | (h, off) :: rest, hs => by
    have i := noPNN_rollSibs rest fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have o : NoPNN off := hs (h, off) List.mem_cons_self
    show NoPNN (Comp.side h (rollSibs rest) off)
    unfold Comp.side
    cases h
    · rw [if_neg (by simp)]; exact noPNN_consNeed o i
    · rw [if_pos rfl]; exact noPNN_consNeed i o

theorem noLax_rollSibs : ∀ sibs : List (Bool × Need), (∀ x ∈ sibs, noLax x.2 = true) →
    noLax (rollSibs sibs) = true
  | [], _ => rfl
  | (h, off) :: rest, hs => by
    have i := noLax_rollSibs rest fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have o : noLax off = true := hs (h, off) List.mem_cons_self
    show noLax (Comp.side h (rollSibs rest) off) = true
    unfold Comp.side
    cases h
    · rw [if_neg (by simp), noLax_consNeed, o, i]; rfl
    · rw [if_pos rfl, noLax_consNeed, o, i]; rfl

/-- `+must-at` keeps "no `%lax`". -/
theorem mustAt_noLax {o : Nat} {ned : Need} {g g' : Gen TM} {r : Nat} {n : Need}
    (h : mustAt o ned g = some ((r, n), g')) : noLax ned = true → noLax n = true := by
  intro hn
  cases ned with
  | lax gg rr hh tt => cases hn
  | both x a b =>
    have h' : (pure (x, Need.both x a b) : CM TM (Nat × Need)) g = some ((r, n), g') := h
    obtain ⟨e, -⟩ := pureO_some h'
    cases e; exact hn
  | this x =>
    have h' : (pure (x, Need.this x) : CM TM (Nat × Need)) g = some ((r, n), g') := h
    obtain ⟨e, -⟩ := pureO_some h'
    cases e; rfl
  | pair p q =>
    have h' : (re >>= fun x => (pure (x, Need.both x p q) : CM TM (Nat × Need))) g = some ((r, n), g') := h
    obtain ⟨x, g1, -, h'⟩ := bindO_some h'
    obtain ⟨e, -⟩ := pureO_some h'
    cases e; exact hn
  | none =>
    have h' : (re >>= fun x => (pure (x, Need.this x) : CM TM (Nat × Need))) g = some ((r, n), g') := h
    obtain ⟨x, g1, -, h'⟩ := bindO_some h'
    obtain ⟨e, -⟩ := pureO_some h'
    cases e; rfl

/-- **What the loop of `+into-need` leaves**: the siblings of the way top down; the need of the edited noun is
`rollTack` of them over the stack so far; the registers counted; normal forms; no `%lax`. -/
theorem intoLoop_law (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g g' : Gen TM) (nd nr : Need), intoLoop o axe ned tack ops g = some ((nd, nr), g') →
    g.re ≤ g'.re ∧ g'.bo = g.bo ∧ ∃ sibs, Follows axe sibs ∧ nr = rollTack (sibs.reverse ++ tack) ∧
      RegsLe g.re g'.re (flattenNeed ned) (flattenNeed nd ++ tackRegs sibs) ∧
      (NoPNN ned → NoPNN nd ∧ ∀ x ∈ sibs, NoPNN x.2) ∧
      (noLax ned = true → noLax nd = true ∧ ∀ x ∈ sibs, noLax x.2 = true) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned tack ops g g' nd nr h
    rw [intoLoop] at h
    by_cases h1 : axe ≤ 1
    · rw [dif_pos h1] at h
      obtain ⟨u, g1, hu, h⟩ := bindO_some h
      obtain ⟨e1, e2⟩ := addOps_cnt hu
      obtain ⟨e, rfl⟩ := pureO_some h
      cases e
      refine ⟨Nat.le_of_eq e1.symm, e2, [], h1, rfl, ?_, fun hn => ⟨hn, fun _ hx => (by cases hx)⟩,
        fun hn => ⟨hn, fun _ hx => (by cases hx)⟩⟩
      rw [show tackRegs [] = [] from rfl, List.append_nil]
      exact RegsLe.refl _ _ _
    · rw [dif_neg h1] at h
      have hm := mas_lt axe (by omega)
      have h2 : 2 ≤ axe := by omega
      have fin : ∀ (ned' off : Need) (ops' : List Pole) (g2 : Gen TM) (k : Nat), g2.re = k →
          intoLoop o (mas axe) ned' ((decide (cap axe = 2), off) :: tack) ops' g2 = some ((nd, nr), g') →
          g.re ≤ k → g2.bo = g.bo →
          (∀ x n, (n ≤ (flattenNeed ned').count x + 1 ∧
              (n ≤ (flattenNeed ned').count x ∨ (k ≤ x ∧ x < g'.re))) → k ≤ g'.re →
            (n + (flattenNeed off).count x ≤ (flattenNeed ned).count x + 1 ∧
              (n + (flattenNeed off).count x ≤ (flattenNeed ned).count x ∨ (g.re ≤ x ∧ x < g'.re)))) →
          (NoPNN ned → NoPNN ned' ∧ NoPNN off) → (noLax ned = true → noLax ned' = true ∧ noLax off = true) →
          g.re ≤ g'.re ∧ g'.bo = g.bo ∧ ∃ sibs, Follows axe sibs ∧ nr = rollTack (sibs.reverse ++ tack) ∧
            RegsLe g.re g'.re (flattenNeed ned) (flattenNeed nd ++ tackRegs sibs) ∧
            (NoPNN ned → NoPNN nd ∧ ∀ x ∈ sibs, NoPNN x.2) ∧
            (noLax ned = true → noLax nd = true ∧ ∀ x ∈ sibs, noLax x.2 = true) := by
        intro ned' off ops' g2 k hk h' hre hbo hR hN hL
        subst hk
        obtain ⟨i1, i2, sibs, iF, iE, iR, iN, iL⟩ := ih _ hm ned' _ ops' g2 g' nd nr h'
        refine ⟨Nat.le_trans hre i1, i2.trans hbo, (decide (cap axe = 2), off) :: sibs, ⟨h2, rfl, iF⟩, ?_, ?_, ?_, ?_⟩
        · rw [iE, List.reverse_cons, List.append_assoc]; rfl
        · intro x
          have hx := hR x _ (iR x) i1
          have e : tackRegs ((decide (cap axe = 2), off) :: sibs) = flattenNeed off ++ tackRegs sibs := rfl
          rw [e]
          simp only [List.count_append] at hx ⊢
          omega
        · intro hn
          obtain ⟨a, b⟩ := hN hn
          obtain ⟨c, d⟩ := iN a
          refine ⟨c, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact b
          · exact d x hx
        · intro hn
          obtain ⟨a, b⟩ := hL hn
          obtain ⟨c, d⟩ := iL a
          refine ⟨c, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact b
          · exact d x hx
      cases ned with
      | none =>
        exact fin Need.none Need.none ops g g.re rfl h (Nat.le_refl _) rfl
          (fun x n hn _ => by simp only [flattenNeed, List.count_nil] at hn ⊢; omega)
          (fun _ => ⟨trivial, trivial⟩) (fun _ => ⟨rfl, rfl⟩)
      | pair p q =>
        refine fin (if decide (cap axe = 2) = true then p else q) (if decide (cap axe = 2) = true then q else p)
          ops g g.re rfl h (Nat.le_refl _) rfl ?_ ?_ ?_
        · intro x n
          cases decide (cap axe = 2) <;> intro hn _ <;>
            simp only [flattenNeed, List.count_append, Bool.false_eq_true, if_false, if_true] at hn ⊢ <;> omega
        · intro hn
          cases decide (cap axe = 2)
          · exact ⟨hn.2.2, hn.2.1⟩
          · exact ⟨hn.2.1, hn.2.2⟩
        · intro hn
          have hn' : (noLax p && noLax q) = true := hn
          rw [Bool.and_eq_true] at hn'
          cases decide (cap axe = 2)
          · exact ⟨hn'.2, hn'.1⟩
          · exact ⟨hn'.1, hn'.2⟩
      | this r =>
        have h' : (re >>= fun l => re >>= fun r' =>
            intoLoop o (mas axe) (Need.this (if decide (cap axe = 2) = true then l else r'))
              ((decide (cap axe = 2), Need.this (if decide (cap axe = 2) = true then r' else l)) :: tack)
              (Pole.con l r' r :: ops)) g = some ((nd, nr), g') := h
        obtain ⟨l, g1, hl, h'⟩ := bindO_some h'
        obtain ⟨rfl, rfl⟩ := (re_retR g).law hl
        obtain ⟨r', g2, hr, h'⟩ := bindO_some h'
        obtain ⟨rfl, rfl⟩ := (re_retR _).law hr
        refine fin _ _ _ _ (g.re + 1 + 1) rfl h' (by omega) rfl ?_ (fun _ => ⟨trivial, trivial⟩)
          (fun _ => ⟨rfl, rfl⟩)
        intro x n
        have ha := c1_spec g.re x
        have hb := c1_spec (g.re + 1) x
        have hc := c1_spec r x
        cases decide (cap axe = 2) <;> intro hn hle <;>
          simp only [flattenNeed, count_cons_c1, List.count_nil, Bool.false_eq_true, if_false, if_true] at hn ⊢ <;>
          omega
      | both r hh t =>
        have h' : (mustAt o hh >>= fun l => mustAt o t >>= fun r' =>
            intoLoop o (mas axe) (if decide (cap axe = 2) = true then l.2 else r'.2)
              ((decide (cap axe = 2), if decide (cap axe = 2) = true then r'.2 else l.2) :: tack)
              (Pole.con l.1 r'.1 r :: ops)) g = some ((nd, nr), g') := h
        obtain ⟨⟨r1, n1⟩, g1, hm1, h'⟩ := bindO_some h'
        obtain ⟨⟨r2, n2⟩, g2, hm2, h'⟩ := bindO_some h'
        obtain ⟨a1, a2, a3, a4⟩ := mustAt_cnt hm1
        obtain ⟨b1, b2, b3, b4⟩ := mustAt_cnt hm2
        have a5 := mustAt_noLax hm1
        have b5 := mustAt_noLax hm2
        refine fin _ _ _ g2 g2.re rfl h' (by omega) (by omega) ?_ ?_ ?_
        · intro x n
          have := a3 x
          have := b3 x
          cases decide (cap axe = 2) <;> intro hn hle <;>
            simp only [flattenNeed, List.count_append, count_cons_c1, Bool.false_eq_true, if_false, if_true]
              at hn ⊢ <;> omega
        · intro hn
          cases decide (cap axe = 2)
          · exact ⟨b4 hn.2, a4 hn.1⟩
          · exact ⟨a4 hn.1, b4 hn.2⟩
        · intro hn
          have hn' : (noLax hh && noLax t) = true := hn
          rw [Bool.and_eq_true] at hn'
          cases decide (cap axe = 2)
          · exact ⟨b5 hn'.2, a5 hn'.1⟩
          · exact ⟨a5 hn'.1, b5 hn'.2⟩
      | lax gg r hh t =>
        refine fin (if decide (cap axe = 2) = true then hh else t) (if decide (cap axe = 2) = true then t else hh)
          _ g g.re rfl h (Nat.le_refl _) rfl ?_ ?_ (fun hn => by cases hn)
        · intro x n
          cases decide (cap axe = 2) <;> intro hn _ <;>
            simp only [flattenNeed, List.count_append, count_cons_c1, Bool.false_eq_true, if_false, if_true]
              at hn ⊢ <;> omega
        · intro hn
          cases decide (cap axe = 2)
          · exact ⟨hn.2, hn.1⟩
          · exact ⟨hn.1, hn.2⟩

/-- What `+into-need` leaves, from its equation. -/
structure IntoT (axe : Nat) (ned nd nr : Need) (g g' : Gen TM) : Prop where
  ax : axe ≠ 0
  re : g.re ≤ g'.re
  bo : g'.bo = g.bo
  sibs : ∃ sibs, Follows axe sibs ∧ nr = rollSibs sibs ∧ (noLax ned = true → ∀ x ∈ sibs, noLax x.2 = true)
  regs : RegsLe g.re g'.re (flattenNeed ned) (flattenNeed nd ++ flattenNeed nr)
  norm : NoPNN ned → NoPNN nd ∧ NoPNN nr
  nolax : noLax ned = true → noLax nd = true ∧ noLax nr = true

theorem intoNeed_law {axe : Nat} {ned nd nr : Need} {o : Nat} {g g' : Gen TM}
    (h : intoNeed axe ned o g = some ((nd, nr), g')) : IntoT axe ned nd nr g g' := by
  unfold intoNeed at h
  by_cases h0 : axe = 0
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  by_cases h1 : axe = 1
  · rw [if_pos h1] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    refine ⟨h0, Nat.le_refl _, rfl, ⟨[], (by show axe ≤ 1; omega), rfl, fun _ _ hx => (by cases hx)⟩, ?_,
      fun hn => ⟨hn, trivial⟩, fun hn => ⟨hn, rfl⟩⟩
    rw [show flattenNeed Need.none = [] from rfl, List.append_nil]
    exact RegsLe.refl _ _ _
  · rw [if_neg h1] at h
    obtain ⟨i1, i2, sibs, iF, iE, iR, iN, iL⟩ := intoLoop_law o axe ned [] [] g g' nd nr h
    rw [List.append_nil, rollTack_rev] at iE
    subst iE
    refine ⟨h0, i1, i2, ⟨sibs, iF, rfl, fun hn => (iL hn).2⟩, fun x => ?_,
      fun hn => ⟨(iN hn).1, noPNN_rollSibs sibs (iN hn).2⟩, fun hn => ⟨(iL hn).1, noLax_rollSibs sibs (iL hn).2⟩⟩
    have := iR x
    simp only [List.count_append, count_rollSibs] at this ⊢
    exact this

/-- The two needs that `+into-need` makes have their registers distinct and below `re-gen`. -/
theorem IntoT.needOK {axe : Nat} {ned nd nr : Need} {g g' : Gen TM} (T : IntoT axe ned nd nr g g')
    (hk : NeedOK g.re ned) : NeedOK g'.re nd ∧ NeedOK g'.re nr := by
  obtain ⟨hnd, mem⟩ := T.regs.nodup hk.1 hk.2
  have hlt : ∀ x ∈ flattenNeed nd ++ flattenNeed nr, x < g'.re := fun x hx => by
    rcases mem x hx with h | h
    · exact h.2
    · exact Nat.lt_of_lt_of_le (hk.2 x h) T.re
  exact needOK_pair ⟨hnd, hlt⟩

/-! ## The looks -/

/-- The fold of `+into-sure` over the looks returns at an axis that is not 0 when no look is at the axis 0. -/
theorem intoLok_ret {axe : Nat} {lok : LS} (ha : axe ≠ 0) (h0 : 0 ∉ HoonSet.toList lok) :
    ∃ r, intoLok axe lok = some r := by
  unfold intoLok
  generalize HoonSet.toList lok = l at h0
  generalize ((HoonSet.empty, HoonSet.empty) : LS × LS) = acc
  induction l generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons a rest ih =>
    have ha' : a ≠ 0 := fun e => h0 (by rw [e]; exact List.mem_cons_self)
    have hr : 0 ∉ rest := fun e => h0 (List.mem_cons_of_mem _ e)
    obtain ⟨d, r⟩ := acc
    simp only [List.foldl_cons, intoStep, Option.bind_some, if_neg ha]
    split
    next hg => rcases gep_crash'.1 hg with e | e
               · exact absurd e ha
               · exact absurd e ha'
    next => exact ih hr _
    next => split <;> exact ih hr _

/-- The looks of the new part are the looks under the axis, each from 2 on; the looks of the edited noun are
looks of the need. -/
theorem intoLok_mem {axe : Nat} {lok ld lr : LS} (h : intoLok axe lok = some (ld, lr)) :
    (∀ z ∈ HoonSet.toList ld, ∃ a ∈ HoonSet.toList lok, a = Hoon.pegF axe z ∧ 2 ≤ z) ∧
    (∀ z ∈ HoonSet.toList lr, z ∈ HoonSet.toList lok) := by
  obtain ⟨-, D, R⟩ := IntoLook.foldl_intoStep axe _ _ _ _ _ h
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases (D z).1 hz with e | ⟨a, ha, hg, hz1⟩
    · exact absurd e (HoonSet.mem_empty _)
    · obtain ⟨_, hz', e, _⟩ := gep_some' hg
      exact ⟨a, ha, e, by omega⟩
  · rcases (R z).1 hz with e | ⟨a, ha, _, rfl⟩
    · exact absurd e (HoonSet.mem_empty _)
    · exact ha

/-- What `+into-sure` leaves, from its equation. -/
structure IntoSureT (axe : Nat) (sur sd sr : Sure LS) (g g' : Gen TM) : Prop where
  lok : ∃ lr, intoLok axe sur.lok = some (sd.lok, lr) ∧ sr.lok = (if axe = 1 then lr else HoonSet.put lr axe)
  ned : IntoT axe sur.ned sd.ned sr.ned g g'

theorem intoSure_law {axe : Nat} {sur sd sr : Sure LS} {o : Nat} {g g' : Gen TM}
    (h : intoSure axe sur o g = some ((sd, sr), g')) : IntoSureT axe sur sd sr g g' := by
  unfold intoSure at h
  obtain ⟨⟨ld, lr⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨⟨nd, nr⟩, g1⟩, hn, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact ⟨⟨lr, hl, rfl⟩, intoNeed_law hn⟩

/-- (LOOK0) of the two needs of `+into-sure`. -/
theorem IntoSureT.look0 {axe : Nat} {sur sd sr : Sure LS} {g g' : Gen TM} (T : IntoSureT axe sur sd sr g g')
    (h0 : Look0 sur) : Look0 sd ∧ Look0 sr := by
  obtain ⟨lr, hl, hs⟩ := T.lok
  obtain ⟨D, R⟩ := intoLok_mem hl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, _, h2⟩ := D 0 h
    omega
  · have h' : 0 ∈ HoonSet.toList sr.lok := h
    rw [hs] at h'
    by_cases h1 : axe = 1
    · rw [if_pos h1] at h'; exact h0 (R 0 h')
    · rw [if_neg h1] at h'
      rcases (HoonSet.mem_put _ _ _).1 h' with e | e
      · exact T.ned.ax e.symm
      · exact h0 (R 0 e)

/-- **`+into-sure` returns** under (LOOK0) at a block, at an axis that is not 0. -/
theorem intoSure_keeps {axe : Nat} {sur : Sure LS} {o : Nat} {g : Gen TM} (ha : axe ≠ 0) (h0 : Look0 sur)
    (hb : Blk g o) :
    Ret (intoSure axe sur o : CM TM (Sure LS × Sure LS)) g (fun r g' => KeepsR g g' ∧
      IntoSureT axe sur r.1 r.2 g g') := by
  obtain ⟨⟨ld, lr⟩, hl⟩ := intoLok_ret ha h0
  obtain ⟨⟨nd, nr⟩, g', e, k⟩ := intoNeed_retRR (ned := sur.ned) ha hb
  have E : intoSure axe sur o g =
      some (((⟨nd, ld⟩ : Sure LS), (⟨nr, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS)), g') := by
    simp [intoSure, hl, e]
  exact ⟨_, g', E, k, intoSure_law E⟩

end Formalization.SkaModel.Total
