import proofs.Total.RetCons
import proofs.Sound.Run.RunSoftInto

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+into` at mono `|` keeps the clauses

The counterpart of `RetSplit.lean` for the arm of the case `%10`.  `+into` takes the need of the edited noun
apart into the need of the new part (the donor) and the need of the noun that is edited (the recipient), at an
axis that is not 0 ((N10-AXIS)).

* The need: `intoLoop_retRR` (the loop of `+into-need` returns at a block), `intoLoop_law` (what it leaves: the
  siblings of the way, the registers counted, normal forms, no `%lax`), `intoSure_keeps`.
* The looks: `intoLok_ret` under (LOOK0); `softLook_under` ((SOFT-SANE) of the donor's part).
* The entries: `softIntoLoop_sharp` (the two crash sites of the loop of `+soft-into` are not reached: the need
  of the edited noun is `rollSibs` of the siblings, so it is `%none` or a pair on the way), `intoEntS_sharp`
  (counterpart of `splitEntS_sharp`), and `intoLS_keeps` (counterpart of `splitLS_keeps`).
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
    rw [intoLoop.eq_def]
    by_cases h1 : axe ≤ 1
    · rw [dite_eq_left h1]
      refine Ret.bind (addOps_retRR hb ops) fun _ g1 k1 => ?_
      exact Ret.pure k1
    · rw [dite_eq_right h1]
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
  rw [ite_eq_right ha]
  by_cases h1 : axe = 1
  · rw [ite_eq_left h1]; exact Ret.pure (KeepsR.refl g)
  · rw [ite_eq_right h1]; exact intoLoop_retRR o axe ned [] [] g hb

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
  · rw [ite_eq_left h, h.1, h.2]; rfl
  · rw [ite_eq_right h]; rfl

theorem count_rollSibs (x : Nat) : ∀ sibs : List (Bool × Need),
    (flattenNeed (rollSibs sibs)).count x = (tackRegs sibs).count x
  | [] => rfl
  | (h, off) :: rest => by
    have ih := count_rollSibs x rest
    unfold tackRegs at ih ⊢
    show (flattenNeed (Comp.side h (rollSibs rest) off)).count x = _
    unfold Comp.side
    cases h
    · rw [ite_eq_right (by simp), flatten_consNeed, List.count_append, List.flatMap_cons, List.count_append, ih]
    · rw [ite_eq_left rfl, flatten_consNeed, List.count_append, List.flatMap_cons, List.count_append, ih]
      exact Nat.add_comm _ _

theorem noPNN_rollSibs : ∀ sibs : List (Bool × Need), (∀ x ∈ sibs, NoPNN x.2) → NoPNN (rollSibs sibs)
  | [], _ => trivial
  | (h, off) :: rest, hs => by
    have i := noPNN_rollSibs rest fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have o : NoPNN off := hs (h, off) List.mem_cons_self
    show NoPNN (Comp.side h (rollSibs rest) off)
    unfold Comp.side
    cases h
    · rw [ite_eq_right (by simp)]; exact noPNN_consNeed o i
    · rw [ite_eq_left rfl]; exact noPNN_consNeed i o

theorem noLax_rollSibs : ∀ sibs : List (Bool × Need), (∀ x ∈ sibs, noLax x.2 = true) →
    noLax (rollSibs sibs) = true
  | [], _ => rfl
  | (h, off) :: rest, hs => by
    have i := noLax_rollSibs rest fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have o : noLax off = true := hs (h, off) List.mem_cons_self
    show noLax (Comp.side h (rollSibs rest) off) = true
    unfold Comp.side
    cases h
    · rw [ite_eq_right (by simp), noLax_consNeed, o, i]; rfl
    · rw [ite_eq_left rfl, noLax_consNeed, o, i]; rfl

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
    rw [intoLoop.eq_def] at h
    by_cases h1 : axe ≤ 1
    · rw [dite_eq_left h1] at h
      obtain ⟨u, g1, hu, h⟩ := bindO_some h
      obtain ⟨e1, e2⟩ := addOps_cnt hu
      obtain ⟨e, rfl⟩ := pureO_some h
      cases e
      refine ⟨Nat.le_of_eq e1.symm, e2, [], h1, rfl, ?_, fun hn => ⟨hn, fun _ hx => (by cases hx)⟩,
        fun hn => ⟨hn, fun _ hx => (by cases hx)⟩⟩
      rw [show tackRegs [] = [] from rfl, List.append_nil]
      exact RegsLe.refl _ _ _
    · rw [dite_eq_right h1] at h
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
            simp only [flattenNeed, List.count_append, Bool.false_eq_true, ite_false, ite_true] at hn ⊢ <;> omega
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
          simp only [flattenNeed, count_cons_c1, List.count_nil, Bool.false_eq_true, ite_false, ite_true] at hn ⊢ <;>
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
            simp only [flattenNeed, List.count_append, count_cons_c1, Bool.false_eq_true, ite_false, ite_true]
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
            simp only [flattenNeed, List.count_append, count_cons_c1, Bool.false_eq_true, ite_false, ite_true]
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
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : axe = 1
  · rw [ite_eq_left h1] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    refine ⟨h0, Nat.le_refl _, rfl, ⟨[], (by show axe ≤ 1; omega), rfl, fun _ _ hx => (by cases hx)⟩, ?_,
      fun hn => ⟨hn, trivial⟩, fun hn => ⟨hn, rfl⟩⟩
    rw [show flattenNeed Need.none = [] from rfl, List.append_nil]
    exact RegsLe.refl _ _ _
  · rw [ite_eq_right h1] at h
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
  rw [← mem_looks] at h0
  generalize looks lok = l at h0
  generalize ((HoonSet.empty, HoonSet.empty) : LS × LS) = acc
  induction l generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons a rest ih =>
    have ha' : a ≠ 0 := fun e => h0 (by rw [e]; exact List.mem_cons_self)
    have hr : 0 ∉ rest := fun e => h0 (List.mem_cons_of_mem _ e)
    obtain ⟨d, r⟩ := acc
    simp only [List.foldl_cons, intoStep, Option.bind_some, ite_eq_right ha]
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
  simp only [mem_looks] at D R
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
    · rw [ite_eq_left h1] at h'; exact h0 (R 0 h')
    · rw [ite_eq_right h1] at h'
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

/-! ## (SOFT-SANE) of the new part -/

/-- **(SOFT-SANE) under an axis**: when every look of `lh` is a look of `lok` under `ax`, from 2 on, the part that
`+soft-rel` gives at `ax` is sane against `lh`.  (`softLook_half` is the case of the axes 2 and 3.) -/
theorem softLook_under {p : SoftPart} {lok lh : LS} {ax : Nat} (hax : 1 ≤ ax)
    (hmem : ∀ z ∈ HoonSet.toList lh, ∃ a ∈ HoonSet.toList lok, a = Hoon.pegF ax z ∧ 2 ≤ z)
    (h : softLook p lok = some true) {node pre : Nat}
    (hr : softRel p.node p.pre ax = some (node, pre)) :
    softLook ⟨p.o, node, if node = 0 then 1 else Hoon.pegF 1 pre⟩ lh = some true := by
  rw [softLook_true] at h ⊢
  by_cases hn : node = 0
  · exact Or.inl hn
  · right
    show LookOK (if node = 0 then 1 else Hoon.pegF 1 pre) _
    rw [ite_eq_right hn]
    unfold softRel at hr
    by_cases hpn : p.node = 0
    · rw [ite_eq_left hpn] at hr
      have hr' : ((0 : Nat), (1 : Nat)) = (node, pre) := Option.some.inj hr
      cases hr'; exact absurd rfl hn
    rw [ite_eq_right hpn] at hr
    have hold := h.resolve_left hpn
    intro z hz
    obtain ⟨a, ha, ea, hz2⟩ := hmem z hz
    have hoa := hold a ha
    cases hg : gep ax p.pre with
    | none => rw [hg] at hr; cases hr
    | some d =>
      rw [hg] at hr
      cases d with
      | some d =>
        have hr' : (p.node, d) = (node, pre) := Option.some.inj hr
        have hd2 : d = pre := congrArg Prod.snd hr'
        subst hd2
        obtain ⟨_, hd, e, _⟩ := gep_some' hg
        rw [zpeg_left d hd]
        rw [e, ea] at hoa
        exact gep_peg_inv hax hd (by omega) hoa
      | none =>
        cases hg2 : gep p.pre ax with
        | none => rw [hg2] at hr; cases hr
        | some y =>
          rw [hg2] at hr
          cases y with
          | none =>
            have hr' : ((0 : Nat), (1 : Nat)) = (node, pre) := Option.some.inj hr
            cases hr'; exact absurd rfl hn
          | some y =>
            exfalso
            obtain ⟨hp1, hy, e, _⟩ := gep_some' hg2
            have e3 : a = Hoon.pegF p.pre (Hoon.pegF y z) := by
              rw [ea, e, mpeg_assoc p.pre hy z (by omega)]
            have hyz := mpeg_pos hy (by omega : 1 ≤ z)
            rw [gep_under hp1 hyz e3] at hoa
            rcases hoa with hoa | hoa
            · cases hoa
            · have h1 : Hoon.pegF y z = 1 := by injection hoa with h'; injection h'
              have h5 := zpeg_ge y z (by omega)
              have hy1 : y = 1 := by omega
              rw [hy1, zpeg_left z (by omega)] at h1
              omega

/-! ## The entries: what the gates leave, for the clauses of `NeedT` -/

/-- What `+soft-make` hands back, as a list of entries at new labels. -/
theorem make_new {b0 b1 : Nat} {way : LazyWay} {sur : Sure LS} {r : List (LazyEnt LS)}
    (h : (r = [] ∧ sureEmpty sur = true) ∨ ∃ n, r = [⟨n, way, sur⟩] ∧ sureEmpty sur = false ∧ b0 ≤ n ∧ n < b1) :
    (r.map fun e => e.o).Nodup ∧
    (∀ y ∈ r, y.way = way ∧ sureEmpty y.sure = false ∧ b0 ≤ y.o ∧ y.o < b1 ∧ y.sure = sur) ∧
    ∀ x, (regsE r).count x ≤ (flattenNeed sur.ned).count x := by
  rcases h with ⟨rfl, _⟩ | ⟨n, rfl, hne, lo, hi⟩
  · exact ⟨List.nodup_nil, fun _ h => (by cases h), fun x => (by simp [regsE])⟩
  · refine ⟨(by simp), fun y hy => ?_, fun x => (by simp [regsE])⟩
    have hy' : y = ⟨n, way, sur⟩ := by simpa using hy
    subst hy'
    exact ⟨rfl, hne, lo, hi, rfl⟩

/-- **What the loop of `+soft-into` leaves**: the new part's entries as they were, and in front of the others one
entry at a new label for each sibling of the way that needs something. -/
theorem softIntoLoop_tidy (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ (rut : Nat) (ned : Need) (i : Nat) (out : List (LazyEnt LS)) (s s' : GenSf TM)
      (r : List (LazyEnt LS) × List (LazyEnt LS)),
    softIntoLoop p way bd ned i rut out s = some (r, s') → 1 ≤ i →
    s'.g.re = s.g.re ∧ s.g.bo ≤ s'.g.bo ∧ r.1 = bd ∧ ∃ news, r.2 = news ++ out ∧
      (news.map fun e => e.o).Nodup ∧
      (∀ y ∈ news, y.way = way ∧ sureEmpty y.sure = false ∧ s.g.bo ≤ y.o ∧ y.o < s'.g.bo) ∧
      (∀ x, (regsE news).count x ≤ (flattenNeed ned).count x) ∧
      (NoPNN ned → ∀ y ∈ news, NoPNN y.sure.ned) := by
  intro rut
  induction rut using Nat.strongRecOn with
  | ind rut ih =>
    intro ned i out s s' r h hi
    rw [softIntoLoop.eq_def] at h
    have stop : (pure (bd, out) : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) s = some (r, s') →
        s'.g.re = s.g.re ∧ s.g.bo ≤ s'.g.bo ∧ r.1 = bd ∧ ∃ news, r.2 = news ++ out ∧
          (news.map fun e => e.o).Nodup ∧
          (∀ y ∈ news, y.way = way ∧ sureEmpty y.sure = false ∧ s.g.bo ≤ y.o ∧ y.o < s'.g.bo) ∧
          (∀ x, (regsE news).count x ≤ (flattenNeed ned).count x) ∧
          (NoPNN ned → ∀ y ∈ news, NoPNN y.sure.ned) := by
      intro h
      obtain ⟨rfl, rfl⟩ := pureO_some h
      exact ⟨rfl, Nat.le_refl _, rfl, [], rfl, List.nodup_nil, fun _ hy => (by cases hy),
        fun x => (by simp [regsE]), fun _ _ hy => (by cases hy)⟩
    by_cases h1 : rut ≤ 1
    · rw [dite_eq_left h1] at h
      exact stop h
    · rw [dite_eq_right h1] at h
      have hm := mas_lt rut (by omega)
      have hc := cap_23' rut (by omega)
      cases ned with
      | none => exact stop h
      | this _ => cases h
      | both _ _ _ => cases h
      | lax _ _ _ _ => cases h
      | pair pn qn =>
        have h' : (match needFrom (Hoon.pegF i (if cap rut = 2 then 3 else 2)) (if cap rut = 2 then qn else pn) with
            | Option.none => (crashS : CMS TM (List (LazyEnt LS) × List (LazyEnt LS)))
            | some nf => do
              let b ← softMake p (Hoon.pegF i (if cap rut = 2 then 3 else 2))
                (Hoon.pegF i (if cap rut = 2 then 3 else 2)) way (⟨nf, HoonSet.empty⟩ : Sure LS)
              softIntoLoop p way bd (if cap rut = 2 then pn else qn) (Hoon.pegF i (cap rut)) (mas rut)
                (b ++ out)) s = some (r, s') := h
        have key : ∃ on off : Need, (if cap rut = 2 then pn else qn) = on ∧ (if cap rut = 2 then qn else pn) = off ∧
            (∀ x, (flattenNeed on).count x + (flattenNeed off).count x = (flattenNeed (Need.pair pn qn)).count x) ∧
            (NoPNN (Need.pair pn qn) → NoPNN on ∧ NoPNN off) := by
          by_cases hc2 : cap rut = 2
          · exact ⟨pn, qn, by rw [ite_eq_left hc2], by rw [ite_eq_left hc2], fun x => (by simp [flattenNeed]),
              fun hn => ⟨hn.2.1, hn.2.2⟩⟩
          · exact ⟨qn, pn, by rw [ite_eq_right hc2], by rw [ite_eq_right hc2],
              fun x => (by simp [flattenNeed, Nat.add_comm]), fun hn => ⟨hn.2.2, hn.2.1⟩⟩
        obtain ⟨on, off, honE, hoffE, hcnt, hnorm⟩ := key
        rw [honE, hoffE] at h'
        have hsib : 1 ≤ Hoon.pegF i (if cap rut = 2 then 3 else 2) := mpeg_pos hi (by split <;> omega)
        generalize Hoon.pegF i (if cap rut = 2 then 3 else 2) = sib at h' hsib
        cases hnf : needFrom sib off with
        | none => rw [hnf] at h'; cases h'
        | some nf =>
          rw [hnf] at h'
          obtain ⟨b, s1, hb, h'⟩ := bindO_some h'
          obtain ⟨d1, d2, d3⟩ := softMake_tidy hb
          obtain ⟨i1, i2, i3, news, i4, i5, i6, i7, i8⟩ :=
            ih _ hm on _ _ s1 s' r h' (mpeg_pos hi (by rcases hc with e | e <;> omega))
          have hnfE : nf = off ∨ (nf = fromPath off sib ∧ off ≠ Need.none) := by
            unfold needFrom at hnf
            by_cases ho : off = Need.none
            · rw [ite_eq_left ho] at hnf; left; exact (Option.some.inj hnf).symm
            · rw [ite_eq_right ho, ite_eq_right (by omega)] at hnf; right; exact ⟨(Option.some.inj hnf).symm, ho⟩
          have hfl : flattenNeed nf = flattenNeed off := by
            rcases hnfE with e | ⟨e, _⟩
            · rw [e]
            · rw [e]; exact RunSpec.flatten_fromPath off sib hsib
          have hno : NoPNN off → NoPNN nf := fun hp => by
            rcases hnfE with e | ⟨e, ho⟩
            · rw [e]; exact hp
            · rw [e]; exact noPNN_fromPath off ho hp sib hsib
          obtain ⟨m1, m2, m3⟩ := make_new d3
          refine ⟨i1.trans d1, Nat.le_trans d2 i2, i3, news ++ b, by rw [i4, List.append_assoc], ?_, ?_, ?_, ?_⟩
          · rw [List.map_append]
            refine List.nodup_append.2 ⟨i5, m1, fun a ha a' ha' eq => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
            obtain ⟨y', hy', rfl⟩ := List.mem_map.1 ha'
            have := (i6 y hy).2.2.1
            have := (m2 y' hy').2.2.2.1
            omega
          · intro y hy
            rcases List.mem_append.1 hy with hy | hy
            · obtain ⟨a, b', c, d⟩ := i6 y hy
              exact ⟨a, b', by omega, d⟩
            · obtain ⟨a, b', c, d, _⟩ := m2 y hy
              exact ⟨a, b', c, by omega⟩
          · intro x
            have e1 := i7 x
            have e2 : (regsE b).count x ≤ (flattenNeed nf).count x := m3 x
            have e3 := hcnt x
            have e4 : regsE (news ++ b) = regsE news ++ regsE b := List.flatMap_append
            rw [e4, List.count_append]
            rw [hfl] at e2
            omega
          · intro hn y hy
            rcases List.mem_append.1 hy with hy | hy
            · exact i8 (hnorm hn).1 y hy
            · rw [(m2 y hy).2.2.2.2]; exact hno (hnorm hn).2

/-- `+soft-into` at one entry, for the clauses of `NeedT`. -/
theorem softInto_tidy {axe : Nat} {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bh, bt), s')) : StepT s s' e bh bt := by
  unfold softInto at h
  obtain ⟨p, s1, h1, h⟩ := bindO_some h
  obtain ⟨rfl, -⟩ := softSaneGot_law h1
  obtain ⟨u, s2, h2, h⟩ := bindO_some h
  have e2 : some ((), ({ s with sofp := HoonMap.del s.sofp e.o } : GenSf TM)) = some (u, s2) := h2
  cases e2
  obtain ⟨⟨don, rec⟩, s3, h3, h⟩ := bindO_some h
  obtain ⟨g3, hg3, rfl⟩ := liftS_law h3
  have T := (intoSure_law hg3).ned
  obtain ⟨bd, s4, h4, h⟩ := bindO_some h
  obtain ⟨bl, s5, h5, h⟩ := bindO_some h
  obtain ⟨d1, d2, d3⟩ := softMake_tidy h4
  obtain ⟨f1, f2, f3⟩ := softMake_tidy h5
  obtain ⟨l1, l2, l3, news, l4, l5, l6, l7, l8⟩ := softIntoLoop_tidy p e.way bd _ _ _ _ _ _ _ h (Nat.le_refl 1)
  have l3' : bh = bd := l3
  have l4' : bt = news ++ bl := l4
  rw [l3', l4']
  have c1' : s.g.re ≤ g3.re := T.re
  have c2' : g3.bo = s.g.bo := T.bo
  have d1' : s4.g.re = g3.re := d1
  have d2' : g3.bo ≤ s4.g.bo := d2
  obtain ⟨m1, m2, m3⟩ := make_new d3
  obtain ⟨n1, n2, n3⟩ := make_new f3
  have m2' : ∀ y ∈ bd, y.way = e.way ∧ sureEmpty y.sure = false ∧ g3.bo ≤ y.o ∧ y.o < s4.g.bo ∧ y.sure = don := m2
  refine ⟨by omega, by omega, ⟨m1, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩, fun x => ?_, fun hn x hx => ?_⟩
  · obtain ⟨a, b, c, d, _⟩ := m2' x hx
    exact ⟨a, b, Or.inr ⟨by omega, by omega⟩⟩
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨l5, n1, fun a ha a' ha' eq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 ha'
    have := (l6 y hy).2.2.1
    have := (n2 y' hy').2.2.2.1
    omega
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, b, c, d⟩ := l6 x hx
      exact ⟨a, b, Or.inr ⟨by omega, d⟩⟩
    · obtain ⟨a, b, c, d, _⟩ := n2 x hx
      exact ⟨a, b, Or.inr ⟨by omega, by omega⟩⟩
  · have h1 := T.regs x
    have h2 : (regsE bd).count x ≤ (flattenNeed don.ned).count x := m3 x
    have h3 : (regsE bl).count x ≤ 0 := n3 x
    have h4 := l7 x
    have e4 : regsE (news ++ bl) = regsE news ++ regsE bl := List.flatMap_append
    rw [e4]
    simp only [List.count_append] at h1 ⊢
    omega
  · rcases hx with hx | hx
    · rw [(m2 x hx).2.2.2.2]; exact (T.norm hn).1
    · rcases List.mem_append.1 hx with hx | hx
      · exact l8 (T.norm hn).2 x hx
      · rw [(n2 x hx).2.2.2.2]; exact trivial

/-- The gate of `+into` at an entry that is no soft label. -/
theorem intoEnt_tidy {axe : Nat} {e : LazyEnt LS} {g g' : Gen TM} {bh bt : List (LazyEnt LS)}
    (h : intoEnt axe e g = some ((bh, bt), g')) (b1 : Nat) :
    g.re ≤ g'.re ∧ g'.bo = g.bo ∧ HalfOf g.bo b1 e bh ∧ HalfOf g.bo b1 e bt ∧
    RegsLe g.re g'.re (flattenNeed e.sure.ned) (regsE bh ++ regsE bt) ∧
    (NoPNN e.sure.ned → ∀ x, x ∈ bh ∨ x ∈ bt → NoPNN x.sure.ned) := by
  unfold intoEnt at h
  obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bindO_some h
  obtain ⟨e1, rfl⟩ := pureO_some h
  cases e1
  have T := (intoSure_law h1).ned
  refine ⟨T.re, T.bo, entIf_half _ _ e sh, entIf_half _ _ e st, fun x => ?_, fun hn x hx => ?_⟩
  · have h1 := T.regs x
    have h2 := entIf_regs e.o e.way sh x
    have h3 := entIf_regs e.o e.way st x
    simp only [List.count_append] at h1 ⊢
    omega
  · rcases hx with hx | hx
    · rw [entIf_sure hx]; exact (T.norm hn).1
    · rw [entIf_sure hx]; exact (T.norm hn).2

/-- The gate of `+into` at one entry. -/
theorem intoEntS_tidy (axe : Nat) (e : LazyEnt LS) (s s' : GenSf TM) (bh bt : List (LazyEnt LS))
    (h : intoEntS axe e s = some ((bh, bt), s')) : StepT s s' e bh bt := by
  unfold intoEntS at h
  obtain ⟨sof, s1, h1, h⟩ := bindO_some h
  have e1 : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  cases e1
  cases hq : HoonMap.get s.sofp e.o with
  | some p =>
    rw [hq] at h
    exact softInto_tidy h
  | none =>
    rw [hq] at h
    obtain ⟨g1, hg, rfl⟩ := liftS_law h
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := intoEnt_tidy hg g1.bo
    exact ⟨Nat.le_of_eq c2.symm, c1, c3, c4, c5, c6⟩

/-- The registers of an entry are registers of the list, and distinct when those of the list are. -/
theorem regsE_mem {es : List (LazyEnt LS)} {y : LazyEnt LS} (hy : y ∈ es) :
    (∀ x ∈ flattenNeed y.sure.ned, x ∈ regsE es) ∧ ((regsE es).Nodup → (flattenNeed y.sure.ned).Nodup) := by
  refine ⟨fun x hx => List.mem_flatMap.2 ⟨y, hy, hx⟩, fun hn => ?_⟩
  induction es with
  | nil => cases hy
  | cons a rest ih =>
    have e : regsE (a :: rest) = flattenNeed a.sure.ned ++ regsE rest := rfl
    rw [e] at hn
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    rcases List.mem_cons.1 hy with rfl | hy
    · exact n1
    · exact ih hy n2

/-- (REGS) of the entries that a gate makes, from the count of its registers. -/
theorem StepT.needOK {s s' : GenSf TM} {e : LazyEnt LS} {bh bt : List (LazyEnt LS)} (T : StepT s s' e bh bt)
    (hk : NeedOK s.g.re e.sure.ned) : ∀ x, x ∈ bh ∨ x ∈ bt → NeedOK s'.g.re x.sure.ned := by
  obtain ⟨hnd, mem⟩ := T.regs.nodup hk.1 hk.2
  obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hnd
  have hlt : ∀ z ∈ regsE bh ++ regsE bt, z < s'.g.re := fun z hz => by
    rcases mem z hz with h | h
    · exact h.2
    · exact Nat.lt_of_lt_of_le (hk.2 z h) T.re
  intro x hx
  rcases hx with hx | hx
  · exact ⟨(regsE_mem hx).2 n1, fun z hz => hlt z (List.mem_append_left _ ((regsE_mem hx).1 z hz))⟩
  · exact ⟨(regsE_mem hx).2 n2, fun z hz => hlt z (List.mem_append_right _ ((regsE_mem hx).1 z hz))⟩

/-! ## The entries: the gates return -/

/-- **`+soft-make` returns** at an axis that is not 0, for a piece that lies at an axis `i` that is not 0 (the
general form of `softMake_sharp`), for a part with node 0 or a prefix that is not 0: at most one entry, at a new label that names a part of the same call. -/
theorem softMake_sharpAt {p : SoftPart} {x i : Nat} (hx : x ≠ 0) (hi : 1 ≤ i) (hp : p.node = 0 ∨ p.pre ≠ 0) (way : LazyWay)
    {sur : Sure LS} {s : GenSf TM}
    (hlk : ∀ node pre, softRel p.node p.pre x = some (node, pre) →
      softLook ⟨p.o, node, if node = 0 then 1 else Hoon.pegF i pre⟩ sur.lok = some true) :
    Ret (softMake p x i way sur : CMS TM (List (LazyEnt LS))) s (fun r s' =>
      KeepsR s.g s'.g ∧ s'.soft = s.soft ∧
      (∀ l, l < s.g.bo ∨ s'.g.bo ≤ l → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      r.length ≤ 1 ∧
      ∀ y ∈ r, y.sure = sur ∧ s.g.bo ≤ y.o ∧ y.o < s'.g.bo ∧ ∃ p', HoonMap.get s'.sofp y.o = some p' ∧
        p'.o = p.o ∧ (p'.node = 0 ∨ p'.pre ≠ 0) ∧ softLook p' sur.lok = some true) := by
  unfold softMake
  by_cases he : sureEmpty sur = true
  · rw [ite_eq_left he]
    exact Ret.pure ⟨KeepsR.refl _, rfl, fun _ _ => rfl, Nat.zero_le _, fun _ h => (by cases h)⟩
  · rw [ite_eq_right he]
    obtain ⟨⟨node, pre⟩, hr⟩ := softRel_some (node := p.node) (pre := p.pre) (x := x) hx hp
    rw [hr]
    refine Ret.bind (softName_ret _ _) fun n s4 h4 => ?_
    obtain ⟨rfl, rfl⟩ := h4
    refine Ret.pure ⟨⟨Keeps.same rfl rfl rfl (Nat.le_succ _), Nat.le_refl _⟩, rfl, fun l hl => ?_,
      Nat.le_refl _, fun y hy => ?_⟩
    · have hne : l ≠ s.g.bo := by
        rcases hl with hl | hl
        · omega
        · have : s.g.bo + 1 ≤ l := hl
          omega
      show HoonMap.get (HoonMap.put s.sofp s.g.bo _) l = _
      rw [HoonMap.get_put, ite_eq_right hne]
    · have hy' : y = ⟨s.g.bo, way, sur⟩ := by simpa using hy
      subst hy'
      refine ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _,
        ⟨p.o, node, if node = 0 then 1 else Hoon.pegF i pre⟩, ?_, rfl, ?_, hlk node pre hr⟩
      · show HoonMap.get (HoonMap.put s.sofp s.g.bo _) s.g.bo = _
        rw [HoonMap.get_put, ite_eq_left rfl]
      · by_cases hn : node = 0
        · exact Or.inl hn
        · right
          show (if node = 0 then 1 else Hoon.pegF i pre) ≠ 0
          rw [ite_eq_right hn]
          have h1 : 1 ≤ pre := (softRel_pre hr).resolve_left hn
          have := mpeg_pos hi h1; omega

/-- **The loop of `+soft-into` returns** on the need of the edited noun that `+into-need` makes (`rollSibs` of the
siblings of the way): neither crash site is reached (the need is `%none` or a pair on the way; `+need-from` is
at an axis that is not 0).  One entry at a new label, with no look, for each sibling that needs something. -/
theorem softIntoLoop_sharp {p : SoftPart} (hp : p.node = 0 ∨ p.pre ≠ 0) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ (sibs : List (Bool × Need)) (rut i : Nat) (out : List (LazyEnt LS)) (s : GenSf TM),
    Follows rut sibs → 1 ≤ i → (∀ x ∈ sibs, noLax x.2 = true) →
    Ret (softIntoLoop p way bd (rollSibs sibs) i rut out : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) s
      (fun r s' => KeepsR s.g s'.g ∧ s'.soft = s.soft ∧
        (∀ l, l < s.g.bo ∨ s'.g.bo ≤ l → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
        r.1 = bd ∧ ∃ news, r.2 = news ++ out ∧ (∀ l, cntAt l news ≤ 1) ∧
        ∀ y ∈ news, s.g.bo ≤ y.o ∧ y.o < s'.g.bo ∧ Look0 y.sure ∧ noLax y.sure.ned = true ∧
          ∃ p', HoonMap.get s'.sofp y.o = some p' ∧ p'.o = p.o ∧ (p'.node = 0 ∨ p'.pre ≠ 0) ∧
            softLook p' y.sure.lok = some true) := by
  intro sibs
  induction sibs with
  | nil =>
    intro rut i out s hF _ _
    have hF' : rut ≤ 1 := hF
    rw [softIntoLoop.eq_def, dite_eq_left hF']
    exact Ret.pure ⟨KeepsR.refl _, rfl, fun _ _ => rfl, rfl, [], rfl, fun l => (by simp [cntAt]),
      fun _ hy => (by cases hy)⟩
  | cons x rest ih =>
    intro rut i out s hF hi hL
    obtain ⟨h, off⟩ := x
    obtain ⟨h2, hh, hFr⟩ := hF
    have hh' : h = decide (cap rut = 2) := hh
    have hoff : noLax off = true := hL (h, off) List.mem_cons_self
    have hc := cap_23' rut h2
    have hval : rollSibs ((h, off) :: rest) = Need.none ∨ ∃ pn qn, rollSibs ((h, off) :: rest) = Need.pair pn qn ∧
        (if cap rut = 2 then pn else qn) = rollSibs rest ∧ (if cap rut = 2 then qn else pn) = off := by
      have e0 : rollSibs ((h, off) :: rest) = Comp.side h (rollSibs rest) off := rfl
      rw [e0]
      unfold Comp.side consNeed
      by_cases hc2 : cap rut = 2
      · have hht : h = true := by rw [hh']; simpa using hc2
        rw [hht, ite_eq_left rfl]
        by_cases hb : rollSibs rest = Need.none ∧ off = Need.none
        · left; rw [ite_eq_left hb]
        · right; rw [ite_eq_right hb]; exact ⟨_, _, rfl, by rw [ite_eq_left hc2], by rw [ite_eq_left hc2]⟩
      · have hhf : h = false := by rw [hh']; simpa using hc2
        rw [hhf, ite_eq_right (by simp)]
        by_cases hb : off = Need.none ∧ rollSibs rest = Need.none
        · left; rw [ite_eq_left hb]
        · right; rw [ite_eq_right hb]; exact ⟨_, _, rfl, by rw [ite_eq_right hc2], by rw [ite_eq_right hc2]⟩
    rw [softIntoLoop.eq_def, dite_eq_right (by omega)]
    rcases hval with e0 | ⟨pn, qn, e0, hon, hoffE⟩
    · rw [e0]
      exact Ret.pure ⟨KeepsR.refl _, rfl, fun _ _ => rfl, rfl, [], rfl, fun l => (by simp [cntAt]),
        fun _ hy => (by cases hy)⟩
    · rw [e0]
      dsimp only
      rw [hon, hoffE]
      have hsib : 1 ≤ Hoon.pegF i (if cap rut = 2 then 3 else 2) := mpeg_pos hi (by split <;> omega)
      generalize Hoon.pegF i (if cap rut = 2 then 3 else 2) = sib at hsib ⊢
      obtain ⟨nf, hnf, hnl⟩ : ∃ nf, needFrom sib off = some nf ∧ noLax nf = true := by
        unfold needFrom
        by_cases ho : off = Need.none
        · exact ⟨off, by rw [ite_eq_left ho], hoff⟩
        · exact ⟨fromPath off sib, by rw [ite_eq_right ho, ite_eq_right (by omega)],
            by rw [noLax_fromPath off sib hsib]; exact hoff⟩
      rw [hnf]
      dsimp only
      refine Ret.bind (softMake_sharpAt (x := sib) (i := sib) (by omega) hsib hp way
        (sur := (⟨nf, HoonSet.empty⟩ : Sure LS)) (s := s) fun node pre _ => ?_) fun b s1 h1 => ?_
      · rw [softLook_true]
        right
        intro a ha
        exact absurd ha (HoonSet.mem_empty a)
      obtain ⟨k1, hsoft1, hsame1, len1, hx1⟩ := h1
      refine (ih (mas rut) (Hoon.pegF i (cap rut)) (b ++ out) s1 hFr
        (mpeg_pos hi (by rcases hc with e | e <;> omega))
        (fun x hx => hL x (List.mem_cons_of_mem _ hx))).mono fun r s2 h2 => ?_
      obtain ⟨k2, hsoft2, hsame2, r1, news, r2, cn, hy2⟩ := h2
      have b1 : s.g.bo ≤ s1.g.bo := k1.keep.bo
      have b2 : s1.g.bo ≤ s2.g.bo := k2.keep.bo
      refine ⟨k1.trans k2, by rw [hsoft2, hsoft1], fun l hl => ?_, r1, news ++ b, by rw [r2, List.append_assoc],
        fun l => ?_, fun y hy => ?_⟩
      · rw [hsame2 l (by omega), hsame1 l (by omega)]
      · rw [cntAt_append]
        have c5 := cntAt_le l b
        have c6 := cn l
        by_cases hlt : l < s1.g.bo
        · have z : cntAt l news = 0 := cntAt_zero fun y hy eq => by
            have := (hy2 y hy).1
            omega
          omega
        · have z : cntAt l b = 0 := cntAt_zero fun y hy eq => by
            have := (hx1 y hy).2.2.1
            omega
          omega
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨lo, hi', l0, nl, p', hp', more⟩ := hy2 y hy
          exact ⟨by omega, hi', l0, nl, p', hp', more⟩
        · obtain ⟨ys, lo, hi', p', hp', po, pn', pl⟩ := hx1 y hy
          refine ⟨lo, by omega, ?_, ?_, p', ?_, po, pn', by rw [ys]; exact pl⟩
          · rw [ys]; exact fun h0 => HoonSet.mem_empty 0 h0
          · rw [ys]; exact hnl
          · rw [hsame2 y.o (Or.inl hi')]; exact hp'

/-- The gate of `+into` at an entry that is no soft label returns: both needs at the block of the entry. -/
theorem intoEnt_keeps {axe : Nat} {e : LazyEnt LS} {g : Gen TM} (ha : axe ≠ 0) (h0 : Look0 e.sure)
    (hb : Blk g e.o) (hk : NeedOK g.re e.sure.ned) :
    Ret (intoEnt axe e : CM TM (List (LazyEnt LS) × List (LazyEnt LS))) g (fun r g' => KeepsR g g' ∧
      ∀ x, x ∈ r.1 ∨ x ∈ r.2 → x.o = e.o ∧ Look0 x.sure ∧ NeedOK g'.re x.sure.ned) := by
  unfold intoEnt
  refine Ret.bind (intoSure_keeps ha h0 hb) fun ht g1 h1 => ?_
  obtain ⟨d, r⟩ := ht
  obtain ⟨k, T⟩ := h1
  have hl0 := T.look0 h0
  have hn := T.ned.needOK hk
  refine Ret.pure ⟨k, fun x hx => ?_⟩
  rcases hx with hx | hx
  · have hx' : x ∈ entIf e.o e.way d := hx
    unfold entIf at hx'
    split at hx'
    · cases hx'
    · have hxe : x = ⟨e.o, e.way, d⟩ := by simpa using hx'
      subst hxe; exact ⟨rfl, hl0.1, hn.1⟩
  · have hx' : x ∈ entIf e.o e.way r := hx
    unfold entIf at hx'
    split at hx'
    · cases hx'
    · have hxe : x = ⟨e.o, e.way, r⟩ := by simpa using hx'
      subst hxe; exact ⟨rfl, hl0.2, hn.2⟩

/-- **The gate of `+into` at one entry**, with the state it leaves (counterpart of `splitEntS_sharp`): a soft label is
retired; the new part, the looks of the edited noun and each sibling of the way that needs something are parts
of their own at new labels; no soft label has two of the entries made. -/
theorem intoEntS_sharp {axe : Nat} (ha : axe ≠ 0) {e : LazyEnt LS} {s : GenSf TM} (hG : GateOK s e.o e.sure)
    (ho : e.o < s.g.bo) :
    Ret (intoEntS axe e : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) s (fun r s' =>
      SplitFrame s s' [e] ∧ (∀ x, x ∈ r.1 ∨ x ∈ r.2 → SplitRel s s' e x) ∧
      ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1 + cntAt l r.2 ≤ 1) := by
  have core : Ret (intoEntS axe e : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) s (fun r s' =>
      SplitFrame s s' [e] ∧
      (∀ x, x ∈ r.1 ∨ x ∈ r.2 → Look0 x.sure ∧ ((HoonMap.get s.sofp e.o = none ∧ x.o = e.o) ∨
        ∃ p p', HoonMap.get s.sofp e.o = some p ∧ s.g.bo ≤ x.o ∧ x.o < s'.g.bo ∧
          HoonMap.get s'.sofp x.o = some p' ∧ p'.o = p.o ∧ (p'.node = 0 ∨ p'.pre ≠ 0) ∧
          softLook p' x.sure.lok = some true ∧ noLax x.sure.ned = true)) ∧
      ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1 + cntAt l r.2 ≤ 1) := by
    unfold intoEntS
    refine Ret.bind (P := fun p s' => HoonMap.get s.sofp e.o = p ∧ s = s') ⟨_, s, rfl, rfl, rfl⟩
      fun q s1 hq => ?_
    obtain ⟨rfl, rfl⟩ := hq
    cases hq : HoonMap.get s.sofp e.o with
    | none =>
      show Ret (Comp.liftS (intoEnt axe e)) s _
      refine (Ret.liftS (intoEnt_keeps ha hG.look (hG.loop.plain hq) hG.regs)).mono fun r s' h => ?_
      obtain ⟨⟨k, hx⟩, hsoft, hsofp⟩ := h
      refine ⟨⟨k, hsoft, fun l _ => Or.inl (by rw [hsofp]), fun l _ => by rw [hsofp]⟩, fun x hxm => ?_,
        fun l p hp => ?_⟩
      · obtain ⟨xo, x0, xn⟩ := hx x hxm
        exact ⟨x0, Or.inl ⟨rfl, xo⟩⟩
      · have hne : ∀ x, x ∈ r.1 ∨ x ∈ r.2 → x.o ≠ l := fun x hxm eq => by
          rw [← eq, (hx x hxm).1, hsofp, hq] at hp; cases hp
        rw [cntAt_zero fun x hx1 => hne x (Or.inl hx1), cntAt_zero fun x hx2 => hne x (Or.inr hx2)]
        omega
    | some p =>
      obtain ⟨hsl, hnl, hbp⟩ := hG.soft p hq
      obtain ⟨c, hc, hbc, hpp⟩ := hG.loop.soft p hq
      show Ret (softInto e axe) s _
      unfold softInto
      refine Ret.bind (P := fun q s' => p = q ∧ s = s') ⟨p, s, by simp [softSaneGot, hq, hsl], rfl, rfl⟩
        fun q s2 h2 => ?_
      obtain ⟨rfl, rfl⟩ := h2
      refine Ret.bind (P := fun _ s' => s' = { s with sofp := HoonMap.del s.sofp e.o }) ⟨(), _, rfl, rfl⟩
        fun _ s3 h3 => ?_
      subst h3
      refine Ret.bind (Ret.liftS (intoSure_keeps (o := p.o) ha hG.look hbp)) fun ht s4 h4 => ?_
      obtain ⟨don, rec⟩ := ht
      obtain ⟨⟨k4, T⟩, hsoft4, hsofp4⟩ := h4
      obtain ⟨lr, hl, hrl⟩ := T.lok
      obtain ⟨sibs, hF, hrn, hsl'⟩ := T.ned.sibs
      obtain ⟨nl1, nl2⟩ := T.ned.nolax hnl
      have hl0 := T.look0 hG.look
      have hax : 1 ≤ axe := by omega
      refine Ret.bind (softMake_sharp (x := axe) ha hpp e.way (sur := don) (s := s4) fun node pre hr =>
        softLook_under hax (intoLok_mem hl).1 hsl hr) fun bd s5 h5 => ?_
      obtain ⟨k5, hsoft5, hsame5, len5, hx5⟩ := h5
      refine Ret.bind (softMake_sharp (p := { p with node := 0 }) (x := 1) (by omega) (Or.inl rfl) e.way
        (sur := (⟨Need.none, rec.lok⟩ : Sure LS)) (s := s5) fun node pre hr => ?_) fun bl s6 h6 => ?_
      · rw [softLook_true]
        left
        have hr' : softRel 0 p.pre 1 = some (node, pre) := hr
        unfold softRel at hr'
        rw [ite_eq_left rfl] at hr'
        have e' : ((0 : Nat), (1 : Nat)) = (node, pre) := Option.some.inj hr'
        exact (congrArg Prod.fst e').symm
      obtain ⟨k6, hsoft6, hsame6, len6, hx6⟩ := h6
      have R := softIntoLoop_sharp hpp e.way bd sibs axe 1 bl s6 hF (Nat.le_refl 1) (hsl' hnl)
      rw [← hrn] at R
      refine R.mono fun r s7 h7 => ?_
      obtain ⟨k7, hsoft7, hsame7, r1, news, r2, cn, hy7⟩ := h7
      have r1' : r.1 = bd := r1
      have b4 : s.g.bo ≤ s4.g.bo := k4.keep.bo
      have b5 : s4.g.bo ≤ s5.g.bo := k5.keep.bo
      have b6 : s5.g.bo ≤ s6.g.bo := k6.keep.bo
      have b7 : s6.g.bo ≤ s7.g.bo := k7.keep.bo
      have hdel : ∀ l, HoonMap.get s4.sofp l = if l = e.o then none else HoonMap.get s.sofp l := fun l => by
        rw [hsofp4]
        show HoonMap.get (HoonMap.del s.sofp e.o) l = _
        rw [HoonMap.get_del]
      refine ⟨⟨k4.trans (k5.trans (k6.trans k7)), by rw [hsoft7, hsoft6, hsoft5, hsoft4], fun l hl' => ?_,
        fun l hl' => ?_⟩, fun x hxm => ?_, fun l q hq' => ?_⟩
      · rw [hsame7 l (Or.inl (by omega)), hsame6 l (Or.inl (by omega)), hsame5 l (Or.inl (by omega)), hdel l]
        by_cases hle : l = e.o
        · rw [ite_eq_left hle]; exact Or.inr ⟨rfl, e, List.mem_cons_self, hle.symm⟩
        · rw [ite_eq_right hle]; exact Or.inl rfl
      · have hl7 : s7.g.bo ≤ l := hl'
        rw [hsame7 l (Or.inr hl7), hsame6 l (Or.inr (by omega)), hsame5 l (Or.inr (by omega)), hdel l,
          ite_eq_right (by omega)]
      · have hxm' : x ∈ bd ∨ x ∈ news ∨ x ∈ bl := by
          rcases hxm with h | h
          · left; rw [← r1']; exact h
          · right; rw [r2] at h; exact List.mem_append.1 h
        rcases hxm' with hxm' | hxm' | hxm'
        · obtain ⟨xs, xlo, xhi, p', hp', po, pn, pl⟩ := hx5 x hxm'
          refine ⟨by rw [xs]; exact hl0.1, Or.inr ⟨p, p', rfl, by omega, by omega, ?_, po, pn,
            by rw [xs]; exact pl, by rw [xs]; exact nl1⟩⟩
          rw [hsame7 x.o (Or.inl (by omega)), hsame6 x.o (Or.inl xhi)]
          exact hp'
        · obtain ⟨xlo, xhi, x0, xnl, p', hp', po, pn, pl⟩ := hy7 x hxm'
          exact ⟨x0, Or.inr ⟨p, p', rfl, by omega, xhi, hp', po, pn, pl, xnl⟩⟩
        · obtain ⟨xs, xlo, xhi, p', hp', po, pn, pl⟩ := hx6 x hxm'
          refine ⟨by rw [xs]; exact hl0.2, Or.inr ⟨p, p', rfl, by omega, by omega, ?_, po, pn,
            by rw [xs]; exact pl, by rw [xs]; rfl⟩⟩
          rw [hsame7 x.o (Or.inl xhi)]
          exact hp'
      · show cntAt l r.1 + cntAt l r.2 ≤ 1
        rw [r1', r2, cntAt_append]
        have c5 := cntAt_le l bd
        have c6 := cntAt_le l bl
        have c7 := cn l
        have z5 : l < s4.g.bo ∨ s5.g.bo ≤ l → cntAt l bd = 0 := fun h => cntAt_zero fun x hx eq => by
          have := (hx5 x hx).2.1
          have := (hx5 x hx).2.2.1
          omega
        have z6 : l < s5.g.bo ∨ s6.g.bo ≤ l → cntAt l bl = 0 := fun h => cntAt_zero fun x hx eq => by
          have := (hx6 x hx).2.1
          have := (hx6 x hx).2.2.1
          omega
        have z7 : l < s6.g.bo → cntAt l news = 0 := fun h => cntAt_zero fun x hx eq => by
          have := (hy7 x hx).1
          omega
        by_cases h5 : l < s5.g.bo
        · have := z6 (Or.inl h5)
          have := z7 (by omega)
          omega
        · by_cases h6 : l < s6.g.bo
          · have := z5 (Or.inr (by omega))
            have := z7 h6
            omega
          · have := z5 (Or.inr (by omega))
            have := z6 (Or.inr (by omega))
            omega
  refine core.eqn.mono fun r s' h => ?_
  obtain ⟨⟨fr, hx, hc⟩, eqn⟩ := h
  have T := intoEntS_tidy axe e s s' r.1 r.2 eqn
  exact ⟨fr, fun x hxm => ⟨(hx x hxm).1, T.needOK hG.regs x hxm, (hx x hxm).2⟩, hc⟩

/-! ## `+into` keeps the bundle -/

/-- The body of `+into` past its block. -/
theorem intoLoopLS_sharp {axe : Nat} (ha : axe ≠ 0) {laz : Lazy LS} {o : Nat} {s : GenSf TM} (hg : GoalOK s laz) (hb : Blk s.g o) :
    Ret (intoLoopLS axe laz o : CMS TM (Lazy LS × Lazy LS)) s (fun r s' => SplitFrame s s' laz.ents ∧
      Look0 r.1.sure ∧ Look0 r.2.sure ∧ NeedOK s'.g.re r.1.sure.ned ∧ NeedOK s'.g.re r.2.sure.ned ∧
      (∀ x, x ∈ r.1.ents ∨ x ∈ r.2.ents → ∃ e ∈ laz.ents, SplitRel s s' e x) ∧
      ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1.ents + cntAt l r.2.ents ≤ 1) := by
  unfold intoLoopLS
  refine Ret.bind (Ret.liftS (intoSure_keeps ha hg.look hb)) fun ht s1 h1 => ?_
  obtain ⟨sh, st⟩ := ht
  obtain ⟨⟨k1, T⟩, hsoft1, hsofp1⟩ := h1
  have hl0 := T.look0 hg.look
  obtain ⟨n1, n2⟩ := T.ned.needOK hg.regs
  have fr1 : SplitFrame s s1 [] :=
    ⟨k1, hsoft1, fun l _ => Or.inl (by rw [hsofp1]), fun l _ => by rw [hsofp1]⟩
  dsimp only
  by_cases hE : laz.ents.isEmpty = true
  · rw [ite_eq_left hE]
    have hnil : laz.ents = [] := List.isEmpty_iff.1 hE
    exact Ret.pure ⟨by rw [hnil]; exact fr1, hl0.1, hl0.2, n1, n2,
      fun x hx => (by rcases hx with hx | hx <;> simp at hx), fun l p _ => by simp [cntAt]⟩
  · rw [ite_eq_right hE]
    have hents : ∀ e ∈ laz.ents, GateOK s1 e.o e.sure ∧ e.o < s1.g.bo := fun e he =>
      ⟨(hg.ents.1 e he).frame fr1 (by rw [hsofp1]), Nat.lt_of_lt_of_le (hg.old e he) k1.keep.bo⟩
    have hpair : SanePair s1 laz.ents := by
      refine List.Pairwise.imp (fun {a b} hab eq => ?_) hg.ents.2
      rw [hsofp1]; exact hab eq
    refine Ret.bind (spinS_sharp (fun _ _ hG ho => intoEntS_sharp ha hG ho) laz.ents s1 hents hpair) fun r s2 h2 => ?_
    obtain ⟨hed, tel⟩ := r
    obtain ⟨fr2, hr2, hc2⟩ := h2
    refine Ret.pure ⟨fr1.trans fr2 (fun _ h => (by cases h)) (fun _ h => h), hl0.1, hl0.2, n1.le fr2.g.re,
      n2.le fr2.g.re, fun x hx => ?_, hc2⟩
    obtain ⟨e, he, x0, xn, hcase⟩ := hr2 x hx
    refine ⟨e, he, x0, xn, ?_⟩
    rcases hcase with ⟨hn, eo⟩ | ⟨p, p', hp, xlo, more⟩
    · exact Or.inl ⟨by rw [← hsofp1]; exact hn, eo⟩
    · exact Or.inr ⟨p, p', by rw [← hsofp1]; exact hp, Nat.le_trans k1.keep.bo xlo, more⟩

theorem intoLoopLS_tidy {axe : Nat} {laz hed tel : Lazy LS} {o : Nat} {s s' : GenSf TM}
    (h : intoLoopLS axe laz o s = some ((hed, tel), s')) :
    ∃ s1 : GenSf TM, s1.g.bo = s.g.bo ∧ s.g.re ≤ s1.g.re ∧
      RegsLe s.g.re s1.g.re (flattenNeed laz.sure.ned) (flattenNeed hed.sure.ned ++ flattenNeed tel.sure.ned) ∧
      (NoPNN laz.sure.ned → NoPNN hed.sure.ned ∧ NoPNN tel.sure.ned) ∧
      SpinT s1 s' laz.ents hed.ents tel.ents := by
  unfold intoLoopLS at h
  obtain ⟨⟨sh, st⟩, s1, h1, h⟩ := bindO_some h
  obtain ⟨g1, hg1, rfl⟩ := liftS_law h1
  have T := (intoSure_law hg1).ned
  have c1 := T.re
  have c2 := T.bo
  have c3 := T.regs
  have c4 := T.norm
  dsimp only at h
  by_cases hE : laz.ents.isEmpty = true
  · rw [ite_eq_left hE] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    have hnil : laz.ents = [] := List.isEmpty_iff.1 hE
    refine ⟨(⟨g1, s.soft, s.sofp⟩ : GenSf TM), c2, c1, c3, c4, ?_⟩
    rw [hnil]
    exact SpinT.nil _
  · rw [ite_eq_right hE] at h
    obtain ⟨⟨hs, ts⟩, s2, h2, h⟩ := bindO_some h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    exact ⟨(⟨g1, s.soft, s.sofp⟩ : GenSf TM), c2, c1, c3, c4, spinSplit_tidy (intoEntS_tidy axe) _ _ _ _ _ h2⟩

/-- **`+into` keeps the clauses** (mono `|`), at an axis that is not 0: from a state with `Fresh` and a need with
`GoalOK` it returns; both needs (the new part's first) have `GoalOK`; the halves share no soft label (`SoftApart`); only the soft labels of the entries of
the need are retired ((RETIRE)); an entry of a half is at a new label or at the label of an entry of the need
((ORIGIN)); the block made is `bo-gen` of the state before. -/
theorem intoLS_keeps {axe : Nat} (ha : axe ≠ 0) {nex : NextL LS} {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz)
    (hth : ThOK s nex.th) :
    Ret (intoLS nex axe : CMS TM (Lazy LS × Lazy LS × Nat)) s (fun r s' => KeepsF s s' ∧ Fresh s' ∧
      GoalOK s' r.1 ∧ GoalOK s' r.2.1 ∧ SoftApart s' r.1.ents r.2.1.ents ∧ Retire s s' nex.laz.ents ∧
      Origin s s' nex.laz.ents r.1.ents ∧ Origin s s' nex.laz.ents r.2.1.ents ∧ r.2.2 = s.g.bo ∧
      Blk s'.g r.2.2 ∧ ApartT r.1 r.2.1 ∧ OriginW s.g.bo nex.laz.ents r.1.ents ∧
      OriginW s.g.bo nex.laz.ents r.2.1.ents ∧
      (∀ x ∈ lazRegs r.1 ++ lazRegs r.2.1, (s.g.re ≤ x ∧ x < s'.g.re) ∨ x ∈ lazRegs nex.laz) ∧
      HoonMap.get s'.sofp s.g.bo = none ∧ s.g.bo < s'.g.bo) := by
  unfold intoLS
  refine Ret.bind (Ret.liftS (emit_retB _ s.g hth.hop)) fun o s1 h1 => ?_
  obtain ⟨⟨k1, eo, eb, hbo⟩, hsoft1, hsofp1⟩ := h1
  subst eo
  have kl : KeepsL s s1 := ⟨k1, hsofp1, SoftHeads.of_eq (by rw [hsoft1])⟩
  have hg1 : GoalOK s1 nex.laz := hg.keepF kl.keepsM.keepsF fun e he p hp => by rw [hsofp1]; exact hp
  refine Ret.bind (intoLoopLS_sharp ha hg1 eb).eqn fun r s2 h2 => ?_
  obtain ⟨h, t⟩ := r
  obtain ⟨⟨fr, h0, t0, hn, tn, hr, hc⟩, eqn⟩ := h2
  have hb2 : s1.g.bo ≤ s2.g.bo := fr.g.keep.bo
  have hb1 : s.g.bo ≤ s1.g.bo := k1.keep.bo
  obtain ⟨sm, m1, m2, m3, m4, m5⟩ := intoLoopLS_tidy eqn
  have hT := halves_tidy (s := s) (s1 := sm) hg.tidy hg.old hg.regsLt (by omega) (Nat.le_trans k1.re m2)
    (m3.mono k1.re (Nat.le_refl _)) m4 m5
  have orig : ∀ x, x ∈ h.ents ∨ x ∈ t.ents → s.g.bo ≤ x.o ∨ ∃ e ∈ nex.laz.ents, e.o = x.o := fun x hx => by
    obtain ⟨e, he, _, _, hcase⟩ := hr x hx
    rcases hcase with ⟨_, eo⟩ | ⟨p, p', _, xlo, _⟩
    · exact Or.inr ⟨e, he, eo.symm⟩
    · exact Or.inl (by omega)
  refine Ret.pure ⟨⟨k1.trans fr.g, fun l hl p hp => ?_, SoftHeads.of_eq (by rw [fr.soft, hsoft1])⟩,
    fun l hl => ?_,
    goalOK_half (half := h) hg1 fr h0 hn (fun x hx => hr x (Or.inl hx)) (fun l p hp => by
      have hc' : cntAt l h.ents + cntAt l t.ents ≤ 1 := hc l p hp
      omega) hT.1,
    goalOK_half (half := t) hg1 fr t0 tn (fun x hx => hr x (Or.inr hx)) (fun l p hp => by
      have hc' : cntAt l h.ents + cntAt l t.ents ≤ 1 := hc l p hp
      omega) hT.2.1,
    fun x hx y hy eq => ?_, fun l p hp => ?_, fun x hx _ => orig x (Or.inl hx),
    fun x hx _ => orig x (Or.inr hx), rfl, eb.keep fr.g.keep, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1,
    hT.2.2.2.2.2, ?_, by omega⟩
  · rcases fr.low l (by omega) with h' | ⟨h', _⟩
    · rw [h', hsofp1] at hp; exact hp
    · rw [h'] at hp; cases hp
  · have hl2 : s2.g.bo ≤ l := hl
    exact ⟨by rw [fr.high l hl2, hsofp1]; exact (hf l (by omega)).1,
      by rw [fr.soft, hsoft1]; exact (hf l (by omega)).2.1,
      (k1.trans fr.g).keep.untag l (Or.inr hl2) (hf l (by omega)).2.2.1, (k1.trans fr.g).keep.term hf.term⟩
  · cases hq : HoonMap.get s2.sofp x.o with
    | none => rfl
    | some p =>
      exfalso
      have hc' : cntAt x.o h.ents + cntAt x.o t.ents ≤ 1 := hc x.o p hq
      have a : 0 < cntAt x.o h.ents := cntAt_pos hx rfl
      have b : 0 < cntAt x.o t.ents := cntAt_pos hy eq.symm
      omega
  · have hlt : l < s.g.bo := by
      rcases Nat.lt_or_ge l s.g.bo with h' | h'
      · exact h'
      · rw [(hf l h').1] at hp; cases hp
    rcases fr.low l (by omega) with h' | ⟨_, e, he, eo⟩
    · exact Or.inl (by rw [h', hsofp1]; exact hp)
    · exact Or.inr ⟨e, he, eo⟩
  · rcases fr.low s.g.bo (by omega) with h' | ⟨h', _⟩
    · rw [h', hsofp1]; exact (hf _ (Nat.le_refl _)).1
    · exact h'

end Formalization.SkaModel.Total
