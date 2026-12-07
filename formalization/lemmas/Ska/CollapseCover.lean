import lemmas.Ska.RunTotalFin
import lemmas.Ska.ShapeColTot

/-! # `CovNode` from the `+shape-collapse` fold (track C1)

`CovNode` (`Ska/RunTotalFin.lean`) asks, at every node of the `%done` run's lazy need, that the
allocated need `nedF` (`+need-ord-alloc-regs` of the collapse's `ord`) covers the target that
`+sure-require-look` makes of the node with the looks `+coerce-lazy` keeps (`CovOrd true false`:
since the author's patch of `+coerce-lazy` a part under a `%both` is read from the `%both`'s
register).  Here it is a THEOREM.

* **`KLe t s`**, the order of what a shape knows: every register of `t` is at or below a register
  of `s` (a `%this` or a `%both`); a `%pair` of two empty halves knows nothing.  It is a preorder
  (`kle_refl`, `kle_trans`), and on a normal `t` (`ordNormal`, no `[[%none ~] [%none ~]]`) it gives
  the cover (`covOrd_of_kle`).
* Every step of the collapse only adds knowledge: `+uni-need-ord` and `+msg-need-ord` know both of
  their sides (`kle_uniOrd_l`/`_r`, `kle_msgOrd_l`/`_r`; the cap `msgCap` and `msgNone` too),
  `+msg-need-ord-fix-aware` both of its sides whatever the fix (`kle_msgFix_l`/`_r`), the trap of
  `+sure-of` its input and the look (`kle_sureLook`, `hitW_of_sureLook`).
* So `+inter2-orig` knows the sure of every node of its first tree (`orig_ex`, whatever the fixed
  point), `+inter1-to-inter2` makes that sure `+sure-of` of the node (`i12_ex`), and
  `+lazy-to-inter1` puts every node of the lazy need under one of its nodes (`l2i_ex`, a bond
  under its parent): **`kle_shapeColT`**.
* A look `+coerce-lazy` keeps is not a position of `nedF` (`axeInNeedL`) and is outside the cape,
  so `ord` has a `%this` or a `%both` above it (`hitW_of_sureLook`), and `+sure-require-look` stays
  below `ord` (`kle_lookPath`).

**`covNode_of_collapse`**: `CovNode` at every node, from the normality of the nodes' needs.
**`covNode_of_run`**: at the `%done` run of `runLCS2`, with no hypothesis (`normRun_s2`,
`l2i_allN_s2`).  The fixed point of `+inter2-collapse` is not used: `+inter2-orig` starts from the
first tree, and `+msg-need-ord-fix-aware` knows both of its sides at any fix.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## What a shape knows -/

/-- **`KLe t s`: what `t` holds, `s` holds**: every register of `t` (a `%this` or a `%both`) is at
or below a register of `s`; a `%pair` whose halves hold nothing holds nothing. -/
def KLe : NeedOrd → NeedOrd → Prop
  | NeedOrd.none, _ => True
  | NeedOrd.this, s => ordWhole s = true
  | NeedOrd.both _ _, s => ordWhole s = true
  | NeedOrd.pair p q, NeedOrd.pair a b => KLe p a ∧ KLe q b
  | NeedOrd.pair p q, NeedOrd.none => KLe p NeedOrd.none ∧ KLe q NeedOrd.none
  | NeedOrd.pair _ _, _ => True

theorem kle_whole {s : NeedOrd} (h : ordWhole s = true) : ∀ t, KLe t s
  | NeedOrd.none => trivial
  | NeedOrd.this => h
  | NeedOrd.both _ _ => h
  | NeedOrd.pair _ _ => by cases s <;> simp_all [ordWhole, KLe]

theorem kle_this (t : NeedOrd) : KLe t NeedOrd.this := kle_whole rfl t

theorem kle_both (t h u : NeedOrd) : KLe t (NeedOrd.both h u) := kle_whole rfl t

theorem kle_refl : ∀ a, KLe a a
  | NeedOrd.none => trivial
  | NeedOrd.this => rfl
  | NeedOrd.both _ _ => rfl
  | NeedOrd.pair p q => ⟨kle_refl p, kle_refl q⟩

/-- What holds nothing is below everything. -/
theorem kle_of_none : ∀ {t : NeedOrd}, KLe t NeedOrd.none → ∀ s, KLe t s
  | NeedOrd.none, _, _ => trivial
  | NeedOrd.this, h, _ => by simp [KLe, ordWhole] at h
  | NeedOrd.both _ _, h, _ => by simp [KLe, ordWhole] at h
  | NeedOrd.pair p q, h, s => by
    cases s with
    | none => exact h
    | pair a b => exact ⟨kle_of_none h.1 a, kle_of_none h.2 b⟩
    | this => trivial
    | both _ _ => trivial

theorem whole_of_kle {b c : NeedOrd} (hb : ordWhole b = true) (h : KLe b c) : ordWhole c = true := by
  cases b <;> simp_all [ordWhole, KLe]

theorem kle_trans : ∀ {a b c : NeedOrd}, KLe a b → KLe b c → KLe a c
  | NeedOrd.none, _, _, _, _ => trivial
  | NeedOrd.this, _, _, h1, h2 => whole_of_kle h1 h2
  | NeedOrd.both _ _, _, _, h1, h2 => whole_of_kle h1 h2
  | NeedOrd.pair p q, b, c, h1, h2 => by
    cases b with
    | none => exact kle_of_none h1 c
    | this => exact kle_whole (whole_of_kle rfl h2) _
    | both _ _ => exact kle_whole (whole_of_kle rfl h2) _
    | pair a' b' =>
      cases c with
      | none => exact ⟨kle_trans h1.1 h2.1, kle_trans h1.2 h2.2⟩
      | pair a'' b'' => exact ⟨kle_trans h1.1 h2.1, kle_trans h1.2 h2.2⟩
      | this => trivial
      | both _ _ => trivial

theorem kle_consOrd {p q x y : NeedOrd} (hp : KLe p x) (hq : KLe q y) :
    KLe (NeedOrd.pair p q) (consOrd x y) := by
  unfold consOrd
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; exact ⟨hp, hq⟩
  · exact ⟨hp, hq⟩

theorem consOrd_kle {p q x y : NeedOrd} (hp : KLe x p) (hq : KLe y q) :
    KLe (consOrd x y) (NeedOrd.pair p q) := by
  unfold consOrd
  split
  · trivial
  · exact ⟨hp, hq⟩

/-- A normal shape that holds nothing is `%none`. -/
theorem eq_none_of_kle : ∀ {t : NeedOrd}, ordNormal t = true → KLe t NeedOrd.none → t = NeedOrd.none
  | NeedOrd.none, _, _ => rfl
  | NeedOrd.this, _, h => by simp [KLe, ordWhole] at h
  | NeedOrd.both _ _, _, h => by simp [KLe, ordWhole] at h
  | NeedOrd.pair p q, hn, h => by
    obtain ⟨hpq, hp, hq⟩ := (ordNormal_pair p q).1 hn
    exact absurd ⟨eq_none_of_kle hp h.1, eq_none_of_kle hq h.2⟩ hpq

/-- Under a register everything is covered. -/
theorem covOrd_tt : ∀ (s t : NeedOrd), CovOrd true true s t
  | NeedOrd.none, _ => by simp [CovOrd]
  | NeedOrd.this, _ => by simp [CovOrd]
  | NeedOrd.pair p q, t => by
    cases t with
    | none => simp [CovOrd]
    | pair a b => exact ⟨covOrd_tt p a, covOrd_tt q b⟩
    | this => simp [CovOrd]
    | both _ _ => simp [CovOrd]
  | NeedOrd.both p q, t => by
    cases t with
    | none => simp [CovOrd]
    | this => simp [CovOrd]
    | pair a b => exact ⟨covOrd_tt p a, covOrd_tt q b⟩
    | both a b => exact ⟨covOrd_tt p a, covOrd_tt q b⟩

/-- **A normal target that `s` knows is covered by `s`** (with the fallback to a `%both`'s
register). -/
theorem covOrd_of_kle : ∀ (s t : NeedOrd), ordNormal t = true → KLe t s → CovOrd true false s t
  | NeedOrd.none, t, hn, h => by
    have := eq_none_of_kle hn h
    subst this; simp [CovOrd]
  | NeedOrd.this, _, _, _ => by simp [CovOrd]
  | NeedOrd.pair a b, t, hn, h => by
    cases t with
    | none => simp [CovOrd]
    | pair p q =>
      obtain ⟨-, hp, hq⟩ := (ordNormal_pair p q).1 hn
      exact ⟨covOrd_of_kle a p hp h.1, covOrd_of_kle b q hq h.2⟩
    | this => simp [KLe, ordWhole] at h
    | both _ _ => simp [KLe, ordWhole] at h
  | NeedOrd.both p q, t, _, _ => by
    cases t with
    | none => simp [CovOrd]
    | this => simp [CovOrd]
    | pair a b => exact ⟨covOrd_tt p a, covOrd_tt q b⟩
    | both a b => exact ⟨covOrd_tt p a, covOrd_tt q b⟩

/-! ## Every step of the collapse only adds knowledge -/

theorem whole_uniBoth (x y : NeedOrd) : ordWhole (uniBoth x y) = true := by
  unfold uniBoth; split <;> rfl

theorem kle_uniOrd_l : ∀ (a b : NeedOrd), KLe a (uniOrd a b)
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, b => by
    cases b with
    | none => rw [uniOrd_none_right]; exact rfl
    | this => rw [uniOrd_self]; exact rfl
    | pair _ _ => unfold uniOrd; simp [ordWhole, KLe]
    | both _ _ => unfold uniOrd; simp [ordWhole, KLe]
  | NeedOrd.both h t, b => by
    cases b with
    | none => rw [uniOrd_none_right]; exact rfl
    | this => unfold uniOrd; simp [ordWhole, KLe]
    | pair p q => rw [uniOrd_bp]; exact kle_whole (whole_uniBoth _ _) _
    | both h' t' =>
      rw [uniOrd_bb]; split
      · exact kle_refl _
      · exact kle_whole (whole_uniBoth _ _) _
  | NeedOrd.pair p q, b => by
    cases b with
    | none => rw [uniOrd_none_right]; exact kle_refl _
    | this => unfold uniOrd; simp [ordWhole, KLe]
    | pair p' q' =>
      rw [uniOrd_pp]; split
      · exact kle_refl _
      · exact kle_consOrd (kle_uniOrd_l p p') (kle_uniOrd_l q q')
    | both h t => rw [uniOrd_pb]; exact kle_whole (whole_uniBoth _ _) _

theorem kle_uniOrd_r (a b : NeedOrd) : KLe b (uniOrd a b) := by
  rw [uniOrd_comm]; exact kle_uniOrd_l b a

theorem kle_msgCap {t r : NeedOrd} (h : KLe t r) : KLe t (msgCap r) := by
  rcases msgCap_or r with e | e <;> rw [e]
  · exact kle_this t
  · exact h

theorem kle_msgNone : ∀ (d : NeedOrd) (c : Cape), KLe d (msgNone d c)
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, c => by cases c <;> exact rfl
  | NeedOrd.pair p q, c => by
    cases c with
    | cell lh lt => exact kle_msgCap (kle_consOrd (kle_msgNone p lh) (kle_msgNone q lt))
    | _ => exact kle_this _
  | NeedOrd.both h t, c => by
    cases c with
    | cell lh lt => exact kle_msgCap (kle_both _ _ _)
    | _ => exact kle_this _

/-- `msgOne` knows its double side (a cell or a `%both` in `msgOrd`). -/
theorem kle_msgOne_d (s d : NeedOrd) (c : Cape) (hd : d ≠ NeedOrd.this) : KLe d (msgOne s d c) := by
  unfold msgOne
  cases c with
  | cell lh lt =>
    dsimp only
    apply kle_msgCap
    cases d with
    | none => trivial
    | this => exact absurd rfl hd
    | both _ _ => simp only [Bool.or_true, ↓reduceIte]; exact kle_both _ _ _
    | pair p q =>
      by_cases hs : s = NeedOrd.this
      · subst hs; simp only [decide_true, Bool.true_or, ↓reduceIte]; exact kle_both _ _ _
      · simp only [hs, decide_false, Bool.false_or, ordHed, ordTel, Bool.false_eq_true, ↓reduceIte]
        exact kle_consOrd (kle_msgNone p lh) (kle_msgNone q lt)
  | _ => exact kle_this _

theorem whole_msgCap_of {x : NeedOrd} (h : ordWhole x = true) : ordWhole (msgCap x) = true := by
  rcases msgCap_or x with e | e <;> rw [e]
  · rfl
  · exact h

/-- `msgOne` from `%this` is a register. -/
theorem whole_msgOne_this (d : NeedOrd) (c : Cape) : ordWhole (msgOne NeedOrd.this d c) = true := by
  unfold msgOne
  cases c with
  | cell lh lt => dsimp only; apply whole_msgCap_of; simp [ordWhole]
  | _ => rfl

theorem kle_msgOne_s {s : NeedOrd} (hs : s = NeedOrd.this ∨ s = NeedOrd.none) (d : NeedOrd) (c : Cape) :
    KLe s (msgOne s d c) := by
  rcases hs with rfl | rfl
  · exact whole_msgOne_this d c
  · trivial

theorem kle_msgOrd : ∀ (a b : NeedOrd) (c : Cape), KLe a (msgOrd a b c) ∧ KLe b (msgOrd a b c)
  | a, b, c => by
    unfold msgOrd
    split
    · next h => subst h; exact ⟨kle_refl _, kle_refl _⟩
    · split
      all_goals first
        | exact ⟨kle_this _, kle_this _⟩
        | exact ⟨trivial, trivial⟩
        | exact ⟨kle_both _ _ _, kle_both _ _ _⟩
        | exact ⟨kle_msgOne_s (Or.inl rfl) _ _, kle_msgOne_d _ _ _ (by rintro rfl; simp_all)⟩
        | exact ⟨kle_msgOne_s (Or.inr rfl) _ _, kle_msgOne_d _ _ _ (by rintro rfl; simp_all)⟩
        | exact ⟨kle_msgOne_d _ _ _ (by rintro rfl; simp_all), kle_msgOne_s (Or.inl rfl) _ _⟩
        | exact ⟨kle_msgOne_d _ _ _ (by rintro rfl; simp_all), kle_msgOne_s (Or.inr rfl) _ _⟩
        | exact ⟨kle_consOrd (kle_msgOrd _ _ _).1 (kle_msgOrd _ _ _).1,
            kle_consOrd (kle_msgOrd _ _ _).2 (kle_msgOrd _ _ _).2⟩

theorem kle_fixEnd {a b x y : NeedOrd} (hx : KLe (ordHed a) x) (hy : KLe (ordTel a) y) :
    KLe a (fixEnd (ordWhole a || ordWhole b) (consOrd x y)) := by
  cases hw : (ordWhole a || ordWhole b)
  · simp only [Bool.or_eq_false_iff] at hw
    have e : fixEnd false (consOrd x y) = consOrd x y := by
      cases h : consOrd x y with
      | none => rfl
      | pair _ _ => rfl
      | this => unfold consOrd at h; split at h <;> cases h
      | both _ _ => unfold consOrd at h; split at h <;> cases h
    rw [e]
    cases a with
    | none => trivial
    | pair p q => exact kle_consOrd hx hy
    | this => simp [ordWhole] at hw
    | both _ _ => simp [ordWhole] at hw
  · apply kle_whole
    unfold fixEnd; split <;> rfl

theorem kle_msgFix : ∀ (fix a b : NeedOrd) (c : Cape), KLe a (msgFix a b fix c) ∧ KLe b (msgFix a b fix c)
  | fix, a, b, c => by
    unfold msgFix
    split
    · next h => subst h; exact ⟨kle_refl _, kle_refl _⟩
    · cases fix with
      | this => exact kle_msgOrd a b c
      | none => exact kle_msgOrd a b c
      | pair fh ft =>
        dsimp only
        split
        · next h => obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, kle_refl _⟩
        · split
          · next h => obtain ⟨rfl, rfl⟩ := h; exact ⟨kle_refl _, trivial⟩
          · refine ⟨kle_fixEnd (kle_msgFix fh _ _ _).1 (kle_msgFix ft _ _ _).1, ?_⟩
            rw [Bool.or_comm]
            exact kle_fixEnd (kle_msgFix fh _ _ _).2 (kle_msgFix ft _ _ _).2
      | both fh ft =>
        dsimp only
        split
        · next h => obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, kle_refl _⟩
        · split
          · next h => obtain ⟨rfl, rfl⟩ := h; exact ⟨kle_refl _, trivial⟩
          · refine ⟨kle_fixEnd (kle_msgFix fh _ _ _).1 (kle_msgFix ft _ _ _).1, ?_⟩
            rw [Bool.or_comm]
            exact kle_fixEnd (kle_msgFix fh _ _ _).2 (kle_msgFix ft _ _ _).2

/-! ## The looks -/

/-- `+axe-in-need` on a shape: `axe` is a position of the shape (reached through cells and
`%both`s). -/
def axInO (axe : Nat) (n : NeedOrd) : Bool :=
  if _h : axe ≤ 1 then true else
  match n with
  | NeedOrd.pair p q => if cap axe = 2 then axInO (mas axe) p else axInO (mas axe) q
  | NeedOrd.both h t => if cap axe = 2 then axInO (mas axe) h else axInO (mas axe) t
  | _ => false
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- A register of the shape (a `%this` or a `%both`) is at `axe` or above it. -/
def hitW (axe : Nat) (n : NeedOrd) : Bool :=
  if _h : axe ≤ 1 then ordWhole n else
  match n with
  | NeedOrd.pair p q => if cap axe = 2 then hitW (mas axe) p else hitW (mas axe) q
  | NeedOrd.none => false
  | _ => true
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem axInO_le1 {axe : Nat} (h : axe ≤ 1) (n : NeedOrd) : axInO axe n = true := by
  rw [axInO.eq_def]; simp [h]

theorem axInO_pair {axe : Nat} (h2 : 2 ≤ axe) (p q : NeedOrd) :
    axInO axe (NeedOrd.pair p q) = if cap axe = 2 then axInO (mas axe) p else axInO (mas axe) q := by
  rw [axInO.eq_def]; simp [show ¬ axe ≤ 1 by omega]

theorem axInO_both {axe : Nat} (h2 : 2 ≤ axe) (p q : NeedOrd) :
    axInO axe (NeedOrd.both p q) = if cap axe = 2 then axInO (mas axe) p else axInO (mas axe) q := by
  rw [axInO.eq_def]; simp [show ¬ axe ≤ 1 by omega]

theorem axInO_none {axe : Nat} (h2 : 2 ≤ axe) : axInO axe NeedOrd.none = false := by
  rw [axInO.eq_def]; simp [show ¬ axe ≤ 1 by omega]

theorem axInO_this {axe : Nat} (h2 : 2 ≤ axe) : axInO axe NeedOrd.this = false := by
  rw [axInO.eq_def]; simp [show ¬ axe ≤ 1 by omega]

theorem hitW_le1 {axe : Nat} (h : axe ≤ 1) (n : NeedOrd) : hitW axe n = ordWhole n := by
  rw [hitW.eq_def]; simp [h]

theorem hitW_pair {axe : Nat} (h2 : 2 ≤ axe) (p q : NeedOrd) :
    hitW axe (NeedOrd.pair p q) = if cap axe = 2 then hitW (mas axe) p else hitW (mas axe) q := by
  rw [hitW.eq_def]; simp [show ¬ axe ≤ 1 by omega]

theorem hitW_none {axe : Nat} (h2 : 2 ≤ axe) : hitW axe NeedOrd.none = false := by
  rw [hitW.eq_def]; simp [show ¬ axe ≤ 1 by omega]

theorem hitW_whole {n : NeedOrd} (hw : ordWhole n = true) (axe : Nat) : hitW axe n = true := by
  rw [hitW.eq_def]
  split
  · exact hw
  · cases n <;> simp_all [ordWhole]

/-- `+axe-in-need` reads the shape. -/
theorem axeInNeedL_ord (axe : Nat) : ∀ ned : Need, axeInNeedL axe ned = axInO axe (needToOrd ned) := by
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned
    by_cases h1 : axe ≤ 1
    · rw [axInO_le1 h1, axeInNeedL.eq_def]; simp [h1]
    · have h2 : 2 ≤ axe := by omega
      have hm := ih (mas axe) (mas_lt axe h2)
      cases ned with
      | none => rw [axeInNeedL_none h2, needToOrd, axInO_none h2]
      | this r => rw [axeInNeedL_this h2, needToOrd, axInO_this h2]
      | pair p q => rw [axeInNeedL_pair h2, needToOrd, axInO_pair h2, hm p, hm q]
      | both r p q => rw [axeInNeedL_both h2, needToOrd, axInO_both h2, hm p, hm q]

theorem not_kle_none_of_whole {z : NeedOrd} (hw : ordWhole z = true) : ¬ KLe z NeedOrd.none := by
  cases z <;> simp_all [ordWhole, KLe]

theorem whole_ordRebuild {n : NeedOrd} (hw : ordWhole n = true) (x : NeedOrd) :
    ordWhole (ordRebuild n x) = true := by
  cases n with
  | none => simp [ordWhole] at hw
  | pair _ _ => simp [ordWhole] at hw
  | this => simp only [ordRebuild]; split <;> rfl
  | both _ _ => simp only [ordRebuild]; split <;> rfl

theorem kle_consOrd_none {a b : NeedOrd} (h : KLe (consOrd a b) NeedOrd.none) :
    KLe a NeedOrd.none ∧ KLe b NeedOrd.none := by
  unfold consOrd at h
  split at h
  · next e => obtain ⟨rfl, rfl⟩ := e; exact ⟨trivial, trivial⟩
  · exact h

theorem sureLook_step (axe : Nat) (h2 : 2 ≤ axe) (new : NeedOrd) :
    sureLook axe new = ordRebuild new (if cap axe = 2 then consOrd (sureLook (mas axe) (ordHalves new).1) (ordHalves new).2
      else consOrd (ordHalves new).1 (sureLook (mas axe) (ordHalves new).2)) := by
  rw [sureLook]; simp [show ¬ axe ≤ 1 by omega]

/-- **The trap of `+sure-of` makes a normal shape hold something.** -/
theorem sureLook_not_empty (axe : Nat) : ∀ Y : NeedOrd, ordNormal Y = true → ¬ KLe (sureLook axe Y) NeedOrd.none := by
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro Y hY h
    by_cases h1 : axe ≤ 1
    · rw [sureLook] at h
      simp only [h1, dif_pos] at h
      split at h
      · simp [KLe, ordWhole] at h
      · next hne => exact hne (eq_none_of_kle hY h)
    · have h2 : 2 ≤ axe := by omega
      have hm := ih (mas axe) (mas_lt axe h2)
      rw [sureLook_step axe h2] at h
      cases Y with
      | this => exact not_kle_none_of_whole (whole_ordRebuild rfl _) h
      | both _ _ => exact not_kle_none_of_whole (whole_ordRebuild rfl _) h
      | none =>
        simp only [ordRebuild] at h
        split at h
        · exact hm _ rfl (kle_consOrd_none h).1
        · exact hm _ rfl (kle_consOrd_none h).2
      | pair p q =>
        obtain ⟨-, hp, hq⟩ := (ordNormal_pair p q).1 hY
        simp only [ordRebuild, ordHalves] at h
        split at h
        · exact hm _ hp (kle_consOrd_none h).1
        · exact hm _ hq (kle_consOrd_none h).2

theorem sureLook_ne_none {axe : Nat} {Y : NeedOrd} (hY : ordNormal Y = true) : sureLook axe Y ≠ NeedOrd.none :=
  fun e => sureLook_not_empty axe Y hY (by rw [e]; trivial)

theorem consOrd_ne_l {a : NeedOrd} (h : a ≠ NeedOrd.none) (b : NeedOrd) : consOrd a b = NeedOrd.pair a b := by
  unfold consOrd; simp [h]

theorem consOrd_ne_r (a : NeedOrd) {b : NeedOrd} (h : b ≠ NeedOrd.none) : consOrd a b = NeedOrd.pair a b := by
  unfold consOrd; simp [h]

/-- **The trap of `+sure-of` knows its input.** -/
theorem kle_sureLook (axe : Nat) : ∀ new : NeedOrd, KLe new (sureLook axe new) := by
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro new
    by_cases h1 : axe ≤ 1
    · rw [sureLook]; simp only [h1, dif_pos]
      split
      · next e => rw [e]; trivial
      · exact kle_refl _
    · have h2 : 2 ≤ axe := by omega
      have hm := ih (mas axe) (mas_lt axe h2)
      rw [sureLook_step axe h2]
      cases new with
      | none => trivial
      | this => exact kle_whole (whole_ordRebuild rfl _) _
      | both _ _ => exact kle_whole (whole_ordRebuild rfl _) _
      | pair p q =>
        simp only [ordRebuild, ordHalves]
        split
        · exact kle_consOrd (hm p) (kle_refl q)
        · exact kle_consOrd (kle_refl p) (hm q)

/-- **A look the shape does not reach as a position, under what knows the look, is under a
register.** -/
theorem hitW_of_sureLook (axe : Nat) : 2 ≤ axe → ∀ (Y X : NeedOrd), ordNormal Y = true →
    KLe (sureLook axe Y) X → axInO axe X = false → hitW axe X = true := by
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h2 Y X hY h hx
    rw [sureLook_step axe h2] at h
    cases X with
    | this => exact hitW_whole rfl axe
    | both _ _ => exact hitW_whole rfl axe
    | none =>
      exfalso
      cases Y with
      | this => exact not_kle_none_of_whole (whole_ordRebuild rfl _) h
      | both _ _ => exact not_kle_none_of_whole (whole_ordRebuild rfl _) h
      | none =>
        simp only [ordRebuild] at h
        split at h
        · exact sureLook_not_empty _ _ rfl (kle_consOrd_none h).1
        · exact sureLook_not_empty _ _ rfl (kle_consOrd_none h).2
      | pair p q =>
        obtain ⟨-, hp, hq⟩ := (ordNormal_pair p q).1 hY
        simp only [ordRebuild, ordHalves] at h
        split at h
        · exact sureLook_not_empty _ _ hp (kle_consOrd_none h).1
        · exact sureLook_not_empty _ _ hq (kle_consOrd_none h).2
    | pair a b =>
      rw [axInO_pair h2] at hx
      rw [hitW_pair h2]
      have hY1 := ordNormal_halves1 hY
      have hY2 := ordNormal_halves2 hY
      have hw : ordWhole Y = false := by
        cases Y with
        | none => rfl
        | pair _ _ => rfl
        | this => exact absurd h (fun h' => by
            have := whole_of_kle (whole_ordRebuild rfl _) h'; simp [ordWhole] at this)
        | both _ _ => exact absurd h (fun h' => by
            have := whole_of_kle (whole_ordRebuild rfl _) h'; simp [ordWhole] at this)
      have hr : ∀ x, ordRebuild Y x = x := by
        intro x; cases Y <;> simp_all [ordWhole, ordRebuild]
      rw [hr] at h
      by_cases hc : cap axe = 2
      · simp only [hc, if_true] at h hx ⊢
        rw [consOrd_ne_l (sureLook_ne_none hY1)] at h
        have hm2 : 2 ≤ mas axe := by
          by_cases hlt : 2 ≤ mas axe
          · exact hlt
          · rw [axInO_le1 (by omega)] at hx; cases hx
        exact ih (mas axe) (mas_lt axe h2) hm2 _ a hY1 h.1 hx
      · simp only [hc, if_false] at h hx ⊢
        rw [consOrd_ne_r _ (sureLook_ne_none hY2)] at h
        have hm2 : 2 ≤ mas axe := by
          by_cases hlt : 2 ≤ mas axe
          · exact hlt
          · rw [axInO_le1 (by omega)] at hx; cases hx
        exact ih (mas axe) (mas_lt axe h2) hm2 _ b hY2 h.2 hx

/-! ## `+sure-require-look` -/

theorem cm_bind_some {α β : Type} {x : CM Map α} {f : α → CM Map β} {g : Gen Map} {r : β × Gen Map}
    (h : (x >>= f) g = some r) : ∃ a g1, x g = some (a, g1) ∧ f a g1 = some r := by
  rw [bind_apply] at h
  cases e : x g with
  | none => rw [e] at h; cases h
  | some p => rw [e] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem split3_normal {ned : Need} (h : ordNormal (needToOrd ned) = true) :
    ordNormal (needToOrd (split3 ned).2.1) = true ∧ ordNormal (needToOrd (split3 ned).2.2) = true := by
  cases ned with
  | none => exact ⟨rfl, rfl⟩
  | this _ => exact ⟨rfl, rfl⟩
  | pair p q => exact ((ordNormal_pair _ _).1 h).2
  | both _ p q => exact (ordNormal_both _ _).1 h

theorem consNeed_normal {a b : Need} (ha : ordNormal (needToOrd a) = true) (hb : ordNormal (needToOrd b) = true) :
    ordNormal (needToOrd (consNeed a b)) = true := by
  rw [needToOrd_consNeed]; exact ordNormal_consOrd ha hb

theorem wrapN_normal (o : Option Nat) {y : Need} (h : ordNormal (needToOrd y) = true) :
    ordNormal (needToOrd (wrapN o y)) = true := by
  cases o with
  | none => exact h
  | some r =>
    cases y with
    | none => simp [wrapN, needToOrd, ordNormal]
    | this _ => simp [wrapN, needToOrd, ordNormal]
    | both _ _ _ => simp [wrapN, needToOrd, ordNormal]
    | pair p q =>
      have h' := ((ordNormal_pair _ _).1 h).2
      simp [wrapN, needToOrd, ordNormal_both, h'.1, h'.2]

/-- **`+sure-require-look`'s loop keeps a need normal.** -/
theorem lookPath_normal (axe : Nat) : ∀ (ned : Need) (g : Gen Map) (tgt : Need) (g' : Gen Map),
    lookPath ned axe g = some (tgt, g') → ordNormal (needToOrd ned) = true → ordNormal (needToOrd tgt) = true := by
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned g tgt g' hl hn
    by_cases h1 : axe ≤ 1
    · rw [lookPath.eq_def] at hl
      simp only [h1, dif_pos] at hl
      cases ned with
      | none =>
        obtain ⟨r, g1, -, e⟩ := cm_bind_some hl
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1]; rfl
      | this _ => simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hl; rw [← hl.1]; exact hn
      | pair _ _ => simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hl; rw [← hl.1]; exact hn
      | both _ _ _ => simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hl; rw [← hl.1]; exact hn
    · have h2 : 2 ≤ axe := by omega
      have hm := ih (mas axe) (mas_lt axe h2)
      obtain ⟨hs1, hs2⟩ := split3_normal hn
      rw [lookPath_step ned h2] at hl
      split at hl
      · obtain ⟨x, g1, e1, e2⟩ := cm_bind_some hl
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
        rw [← e2.1]
        exact wrapN_normal _ (consNeed_normal (hm _ _ _ _ e1 hs1) hs2)
      · obtain ⟨x, g1, e1, e2⟩ := cm_bind_some hl
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
        rw [← e2.1]
        exact wrapN_normal _ (consNeed_normal hs1 (hm _ _ _ _ e1 hs2))

/-- **`+sure-require-look`'s loop stays below a shape that has a register above the look.** -/
theorem kle_lookPath (axe : Nat) : ∀ (ned : Need) (X : NeedOrd) (g : Gen Map) (tgt : Need) (g' : Gen Map),
    lookPath ned axe g = some (tgt, g') → KLe (needToOrd ned) X → hitW axe X = true → KLe (needToOrd tgt) X := by
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned X g tgt g' hl hk hw
    by_cases h1 : axe ≤ 1
    · rw [hitW_le1 h1] at hw; exact kle_whole hw _
    · have h2 : 2 ≤ axe := by omega
      have hm := ih (mas axe) (mas_lt axe h2)
      cases X with
      | this => exact kle_this _
      | both _ _ => exact kle_both _ _ _
      | none => rw [hitW_none h2] at hw; cases hw
      | pair a b =>
        rw [hitW_pair h2] at hw
        rw [lookPath_step ned h2] at hl
        have hns : ∀ r h t, ned = Need.this r ∨ ned = Need.both r h t → False := by
          rintro r h t (rfl | rfl) <;> simp [needToOrd, KLe, ordWhole] at hk
        have hk' : KLe (needToOrd (split3 ned).2.1) a ∧ KLe (needToOrd (split3 ned).2.2) b ∧
            (split3 ned).1 = Option.none := by
          cases ned with
          | none => exact ⟨trivial, trivial, rfl⟩
          | pair p q => exact ⟨hk.1, hk.2, rfl⟩
          | this r => exact (hns r Need.none Need.none (Or.inl rfl)).elim
          | both r h t => exact (hns r h t (Or.inr rfl)).elim
        obtain ⟨ka, kb, hnone⟩ := hk'
        split at hl
        · next hc =>
          rw [if_pos hc] at hw
          obtain ⟨x, g1, e1, e2⟩ := cm_bind_some hl
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
          rw [← e2.1, hnone]
          show KLe (needToOrd (consNeed x (split3 ned).2.2)) (NeedOrd.pair a b)
          rw [needToOrd_consNeed]
          exact consOrd_kle (hm _ _ _ _ _ e1 ka hw) kb
        · next hc =>
          rw [if_neg hc] at hw
          obtain ⟨x, g1, e1, e2⟩ := cm_bind_some hl
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
          rw [← e2.1, hnone]
          show KLe (needToOrd (consNeed (split3 ned).2.1 x)) (NeedOrd.pair a b)
          rw [needToOrd_consNeed]
          exact consOrd_kle ka (hm _ _ _ _ _ e1 kb hw)

/-- The loop of `+sure-require-look` keeps an invariant its steps keep. -/
theorem foldLook_inv {I : Need → Prop} : ∀ (xs : List Nat) (acc : CM Map Need),
    (∀ axe ∈ xs, ∀ (ned : Need) (g : Gen Map) (tgt : Need) (g' : Gen Map), I ned →
      lookStep axe ned g = some (tgt, g') → I tgt) →
    (∀ (g : Gen Map) (a : Need) (g' : Gen Map), acc g = some (a, g') → I a) →
    ∀ (g : Gen Map) (t : Need) (g' : Gen Map), (xs.foldl (fun acc axe => acc >>= lookStep axe) acc : CM Map Need) g = some (t, g') → I t
  | [], acc, _, ha, g, t, g', h => ha g t g' h
  | x :: xs, acc, hs, ha, g, t, g', h => by
    rw [List.foldl_cons] at h
    refine foldLook_inv xs _ (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (fun g0 a g1 e => ?_) g t g' h
    obtain ⟨a0, g2, e1, e2⟩ := cm_bind_some e
    exact hs x List.mem_cons_self _ _ _ _ (ha _ _ _ e1) e2

/-- **What `+coerce-lazy` keeps of the looks**: looks of the node, outside the cape, and not
positions of the source need. -/
theorem coerceFold_mem (less : Cape) (ned : Need) : ∀ (xs : List Nat) (s0 l : S),
    xs.foldl (coerceStep less ned) (some s0) = some l →
    ∀ y ∈ HoonSet.toList l, y ∈ HoonSet.toList s0 ∨
      (y ∈ xs ∧ axeInLessCape y less = some false ∧ axeInNeedL y ned = false)
  | [], s0, l, h, y, hy => by
    simp only [List.foldl_nil, Option.some.injEq] at h; subst h; exact Or.inl hy
  | x :: xs, s0, l, h, y, hy => by
    rw [List.foldl_cons] at h
    have step : ∃ s1, coerceStep less ned (some s0) x = some s1 ∧ ∀ z ∈ HoonSet.toList s1,
        z ∈ HoonSet.toList s0 ∨ (z = x ∧ axeInLessCape x less = some false ∧ axeInNeedL x ned = false) := by
      cases e : coerceStep less ned (some s0) x with
      | none => rw [e, coerceFold_none] at h; cases h
      | some s1 =>
        refine ⟨s1, rfl, fun z hz => ?_⟩
        simp only [coerceStep, Option.bind_some] at e
        cases ec : axeInLessCape x less with
        | none => rw [ec] at e; cases e
        | some b =>
          rw [ec] at e
          simp only [Option.bind_some] at e
          cases b with
          | true => simp only [if_true, Option.some.injEq] at e; subst e; exact Or.inl hz
          | false =>
            simp only [Bool.false_eq_true, if_false] at e
            split at e
            · cases e
            · split at e
              · cases e; exact Or.inl hz
              · next hn =>
                cases e
                rcases (HoonSet.mem_put s0 x z).1 hz with rfl | hz'
                · exact Or.inr ⟨rfl, rfl, by simpa using hn⟩
                · exact Or.inl hz'
    obtain ⟨s1, e1, h1⟩ := step
    rw [e1] at h
    rcases coerceFold_mem less ned xs s1 l h y hy with h2 | ⟨h2, h3⟩
    · rcases h1 y h2 with h4 | ⟨rfl, h5⟩
      · exact Or.inl h4
      · exact Or.inr ⟨List.mem_cons_self, h5⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩

theorem coerceLok_mem {lok l : S} {less : Cape} {ned : Need} (h : coerceLok lok less ned = some l) :
    ∀ y ∈ HoonSet.toList l, y ∈ HoonSet.toList lok ∧ axeInLessCape y less = some false ∧ axeInNeedL y ned = false := by
  intro y hy
  rw [coerceLok_eq] at h
  rcases coerceFold_mem less ned _ _ l h y hy with h1 | h1
  · exact absurd h1 (HoonSet.mem_empty y)
  · exact h1

theorem two_le_of_cape {y : Nat} {less : Cape} (h : axeInLessCape y less = some false) : 2 ≤ y := by
  unfold axeInLessCape at h
  split at h
  · cases h
  · next h0 =>
    simp only [Option.some.injEq] at h
    by_cases hl : 2 ≤ y
    · exact hl
    · rw [axeInCape.eq_def] at h
      simp [show y ≤ 1 by omega] at h

/-- **`CovNode` at one node, from what the collapse knows**: the node's need and each look outside
the cape (as the trap of `+sure-of` made it in a normal shape) are known to `needToOrd nedF`. -/
theorem covNode_of_kle {nedF : Need} {less : Cape} {s : Sure S}
    (hn : ordNormal (needToOrd s.ned) = true) (hk : KLe (needToOrd s.ned) (needToOrd nedF))
    (hl : ∀ axe ∈ HoonSet.toList s.lok, axeInLessCape axe less = some false →
      ∃ Y, ordNormal Y = true ∧ KLe (sureLook axe Y) (needToOrd nedF)) :
    CovNode Map nedF less s := by
  intro lok' g tgt g' hc hr
  have hm := coerceLok_mem hc
  have good : ∀ axe ∈ HoonSet.toList lok', 2 ≤ axe ∧ hitW axe (needToOrd nedF) = true := by
    intro axe hax
    obtain ⟨h1, h2, h3⟩ := hm axe hax
    have h2' := two_le_of_cape h2
    obtain ⟨Y, hY, hkY⟩ := hl axe h1 h2
    exact ⟨h2', hitW_of_sureLook axe h2' Y _ hY hkY (by rw [← axeInNeedL_ord]; exact h3)⟩
  have step : ∀ axe ∈ HoonSet.toList lok', ∀ (ned : Need) (g0 : Gen Map) (t : Need) (g1 : Gen Map),
      (KLe (needToOrd ned) (needToOrd nedF) ∧ ordNormal (needToOrd ned) = true) →
      lookStep axe ned g0 = some (t, g1) →
      (KLe (needToOrd t) (needToOrd nedF) ∧ ordNormal (needToOrd t) = true) := by
    intro axe hax ned g0 t g1 hi e
    obtain ⟨h2, hw⟩ := good axe hax
    have e' : lookPath ned axe g0 = some (t, g1) := by
      unfold lookStep at e
      rw [if_neg (show axe ≠ 1 by omega), if_neg (show axe ≠ 0 by omega)] at e
      exact e
    exact ⟨kle_lookPath axe ned _ g0 t g1 e' hi.1 hw, lookPath_normal axe ned g0 t g1 e' hi.2⟩
  rw [sureRequireLook_eq] at hr
  have := foldLook_inv (I := fun n => KLe (needToOrd n) (needToOrd nedF) ∧ ordNormal (needToOrd n) = true)
    _ _ step (fun g0 a g1 e => by
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1]; exact ⟨hk, hn⟩) g tgt g' hr
  exact covOrd_of_kle _ _ this.2 this.1

/-! ## The collapse knows every node -/

mutual
/-- Some node of a `need-inter2` has `P` of its sure. -/
def I2.Ex (P : NeedOrd → Prop) : I2 → Prop
  | I2.mk s f => P s ∨ I2.ExF P f
/-- Some node of the forks has it. -/
def I2.ExF (P : NeedOrd → Prop) : List (I2 × I2) → Prop
  | [] => False
  | (y, n) :: r => I2.Ex P y ∨ I2.Ex P n ∨ I2.ExF P r
end

mutual
/-- Some node of a `need-inter1` has `Q` of its sure need and looks. -/
def I1.Ex (Q : NeedOrd → S → Prop) : I1 S → Prop
  | I1.mk n l f => Q n l ∨ I1.ExF Q f
/-- Some node of the forks has it. -/
def I1.ExF (Q : NeedOrd → S → Prop) : List (I1 S × I1 S) → Prop
  | [] => False
  | (y, n) :: r => I1.Ex Q y ∨ I1.Ex Q n ∨ I1.ExF Q r
end

theorem I1.exF_append_l {Q : NeedOrd → S → Prop} : ∀ (a b : List (I1 S × I1 S)), I1.ExF Q a → I1.ExF Q (a ++ b)
  | [], _, h => by simp [I1.ExF] at h
  | (y, n) :: r, b, h => by
    rw [List.cons_append, I1.ExF]; rw [I1.ExF] at h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (I1.exF_append_l r b h))

theorem I1.exF_append_r {Q : NeedOrd → S → Prop} : ∀ (a b : List (I1 S × I1 S)), I1.ExF Q b → I1.ExF Q (a ++ b)
  | [], _, h => h
  | (y, n) :: r, b, h => by
    rw [List.cons_append, I1.ExF]
    exact Or.inr (Or.inr (I1.exF_append_r r b h))

mutual
theorem I1.ex_and {Q : NeedOrd → S → Prop} {P : NeedOrd → Prop} :
    ∀ t : I1 S, I1.Ex Q t → I1.AllN P t → I1.Ex (fun n l => Q n l ∧ P n) t
  | I1.mk n l f, h, ha => by
    rw [I1.Ex] at h ⊢; rw [I1.AllN] at ha
    rcases h with h | h
    · exact Or.inl ⟨h, ha.1⟩
    · exact Or.inr (I1.exF_and f h ha.2)
theorem I1.exF_and {Q : NeedOrd → S → Prop} {P : NeedOrd → Prop} :
    ∀ f : List (I1 S × I1 S), I1.ExF Q f → I1.AllNF P f → I1.ExF (fun n l => Q n l ∧ P n) f
  | [], h, _ => by simp [I1.ExF] at h
  | (y, n) :: r, h, ha => by
    rw [I1.ExF] at h ⊢; rw [I1.AllNF] at ha
    rcases h with h | h | h
    · exact Or.inl (I1.ex_and y h ha.1)
    · exact Or.inr (Or.inl (I1.ex_and n h ha.2.1))
    · exact Or.inr (Or.inr (I1.exF_and r h ha.2.2))
end

mutual
theorem I2.ex_mono {P P' : NeedOrd → Prop} (hP : ∀ z, P z → P' z) : ∀ t : I2, I2.Ex P t → I2.Ex P' t
  | I2.mk s f, h => by
    rw [I2.Ex] at h ⊢
    rcases h with h | h
    · exact Or.inl (hP s h)
    · exact Or.inr (I2.exF_mono hP f h)
theorem I2.exF_mono {P P' : NeedOrd → Prop} (hP : ∀ z, P z → P' z) : ∀ f : List (I2 × I2), I2.ExF P f → I2.ExF P' f
  | [], h => by simp [I2.ExF] at h
  | (y, n) :: r, h => by
    rw [I2.ExF] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (I2.ex_mono hP y h)
    · exact Or.inr (Or.inl (I2.ex_mono hP n h))
    · exact Or.inr (Or.inr (I2.exF_mono hP r h))
end

section orig
variable (less : Cape)

/-- The loop of `+inter2-orig` knows its accumulator. -/
theorem origLoop_ge (fs : NeedOrd) : ∀ (fk ffk : List (I2 × I2)) (acc o : NeedOrd),
    origLoop less fs fk ffk acc = some o → KLe acc o
  | [], _, acc, o, h => by rw [origLoop] at h; cases h; exact kle_refl _
  | _ :: _, [], _, _, h => by rw [origLoop] at h; cases h
  | (y, n) :: r, (fy, fn) :: fr, acc, o, h => by
    rw [origLoop] at h
    cases ey : orig less y fy with
    | none => rw [ey] at h; cases h
    | some oy =>
      cases en : orig less n fn with
      | none => rw [ey, en] at h; cases h
      | some on =>
        rw [ey, en] at h
        simp only [Option.bind_some] at h
        exact kle_trans (kle_uniOrd_l acc _) (origLoop_ge fs r fr _ o h)

variable {P : NeedOrd → Prop} (hP : ∀ x y, P x → KLe x y → P y)
include hP

mutual
/-- **`+inter2-orig` knows every node of its first tree**, whatever the fixed point. -/
theorem orig_ex : ∀ (t f : I2) (o : NeedOrd), orig less t f = some o → I2.Ex P t → P o
  | I2.mk s fk, I2.mk fs ffk, o, h, ht => by
    rw [orig] at h
    rw [I2.Ex] at ht
    exact origLoop_ex fs fk ffk s o h ht
theorem origLoop_ex (fs : NeedOrd) : ∀ (fk ffk : List (I2 × I2)) (acc o : NeedOrd),
    origLoop less fs fk ffk acc = some o → P acc ∨ I2.ExF P fk → P o
  | [], _, acc, o, h, hx => by
    rw [origLoop] at h; cases h
    rcases hx with hx | hx
    · exact hx
    · simp [I2.ExF] at hx
  | _ :: _, [], _, _, h, _ => by rw [origLoop] at h; cases h
  | (y, n) :: r, (fy, fn) :: fr, acc, o, h, hx => by
    rw [origLoop] at h
    cases ey : orig less y fy with
    | none => rw [ey] at h; cases h
    | some oy =>
      cases en : orig less n fn with
      | none => rw [ey, en] at h; cases h
      | some on =>
        rw [ey, en] at h
        simp only [Option.bind_some] at h
        refine origLoop_ex fs r fr _ o h ?_
        rw [I2.ExF] at hx
        rcases hx with hx | hx | hx | hx
        · exact Or.inl (hP _ _ hx (kle_uniOrd_l acc _))
        · exact Or.inl (hP _ _ (hP _ _ (orig_ex y fy oy ey hx) (kle_msgFix fs oy on less).1) (kle_uniOrd_r acc _))
        · exact Or.inl (hP _ _ (hP _ _ (orig_ex n fn on en hx) (kle_msgFix fs oy on less).2) (kle_uniOrd_r acc _))
        · exact Or.inr hx
end

end orig

section i12
variable (less : Cape) {Q : NeedOrd → S → Prop}

mutual
/-- **`+inter1-to-inter2` makes the sure of a node `+sure-of` of the node.** -/
theorem i12_ex : ∀ (t : I1 S) (t' : I2), i12 less t = some t' → I1.Ex Q t →
    I2.Ex (fun z => ∃ n l, Q n l ∧ sureOfS n l less = some z) t'
  | I1.mk ned lok fk, t', h, hx => by
    rw [I1.Ex] at hx
    rw [i12] at h
    cases e1 : sureOfS ned lok less with
    | none => rw [e1] at h; cases h
    | some z =>
      cases e2 : i12Forks less fk with
      | none => rw [e1, e2] at h; cases h
      | some f =>
        rw [e1, e2] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        rw [← h, I2.Ex]
        rcases hx with hx | hx
        · exact Or.inl ⟨ned, lok, hx, e1⟩
        · exact Or.inr (i12Forks_ex fk f e2 hx)
theorem i12Forks_ex : ∀ (fk : List (I1 S × I1 S)) (f : List (I2 × I2)), i12Forks less fk = some f → I1.ExF Q fk →
    I2.ExF (fun z => ∃ n l, Q n l ∧ sureOfS n l less = some z) f
  | [], f, h, hx => by simp [I1.ExF] at hx
  | (y, n) :: r, f, h, hx => by
    rw [I1.ExF] at hx
    rw [i12Forks] at h
    cases ey : i12 less y with
    | none => rw [ey] at h; cases h
    | some y' =>
      cases en : i12 less n with
      | none => rw [ey, en] at h; cases h
      | some n' =>
        cases er : i12Forks less r with
        | none => rw [ey, en, er] at h; cases h
        | some r' =>
          rw [ey, en, er] at h
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
          rw [← h, I2.ExF]
          rcases hx with hx | hx | hx
          · exact Or.inl (i12_ex y y' ey hx)
          · exact Or.inr (Or.inl (i12_ex n n' en hx))
          · exact Or.inr (Or.inr (i12Forks_ex r r' er hx))
end

end i12

/-- **`+sure-of` knows its input and every look outside the cape** (as the trap made it, in a
normal shape). -/
theorem sureOfS_kle (less : Cape) : ∀ (xs : List Nat) (n z : NeedOrd),
    xs.foldlM (fun new axe => sureStepS less new axe) n = some z → ordNormal n = true →
    KLe n z ∧ ∀ axe ∈ xs, axeInLessCape axe less = some false →
      ∃ Y, ordNormal Y = true ∧ KLe (sureLook axe Y) z
  | [], n, z, h, hn => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨kle_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, n, z, h, hn => by
    rw [List.foldlM_cons] at h
    cases e : sureStepS less n a with
    | none => rw [e] at h; cases h
    | some m =>
      rw [e] at h
      have hstep : (m = n ∧ axeInLessCape a less ≠ some false) ∨ (axeInLessCape a less = some false ∧ m = sureLook a n) := by
        unfold sureStepS at e
        split at e
        · next h1 =>
          cases e
          refine Or.inl ⟨rfl, fun h' => ?_⟩
          subst h1
          have h'' : axeInCape 1 less = false := by simpa [axeInLessCape] using h'
          rw [axeInCape.eq_def] at h''
          simp at h''
        · cases e2 : axeInLessCape a less with
          | none => rw [e2] at e; cases e
          | some b =>
            rw [e2] at e
            simp only [Option.map_some, Option.some.injEq] at e
            cases b with
            | true => simp only [if_true] at e; exact Or.inl ⟨e.symm, by simp⟩
            | false => simp only [Bool.false_eq_true, if_false] at e; exact Or.inr ⟨rfl, e.symm⟩
      have hm : ordNormal m = true := by
        rcases hstep with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hn
        · exact sureLook_normal a n hn
      have hnm : KLe n m := by
        rcases hstep with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact kle_refl _
        · exact kle_sureLook a n
      obtain ⟨k1, k2⟩ := sureOfS_kle less l m z h hm
      refine ⟨kle_trans hnm k1, fun axe hax hc => ?_⟩
      rcases List.mem_cons.1 hax with rfl | hax
      · rcases hstep with ⟨-, hne⟩ | ⟨-, rfl⟩
        · exact absurd hc hne
        · exact ⟨n, hn, k1⟩
      · exact k2 axe hax hc

section l2i
variable {Q : NeedOrd → S → Prop}
  (hQ : ∀ n l n' l', Q n l → KLe n n' → (∀ x ∈ HoonSet.toList l, x ∈ HoonSet.toList l') → Q n' l')
include hQ

/-- **The roll over the bonds of `+lazy-to-inter1`**: the node it starts from, the forks it starts
with and every bond's tree are kept (a bond's root goes into the node). -/
theorem l2iBonds_ex : ∀ (b : List (Nat × Lazy S)) (ned : NeedOrd) (lok : S) (fk : List (I1 S × I1 S)),
    Q ned lok ∨ I1.ExF Q fk ∨ (∃ e ∈ b, I1.Ex Q (l2i e.2)) → I1.Ex Q (l2iBonds b ned lok fk)
  | [], ned, lok, fk, h => by
    rw [l2iBonds, I1.Ex]
    rcases h with h | h | ⟨e, he, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd he List.not_mem_nil
  | (o, i) :: r, ned, lok, fk, h => by
    rw [l2iBonds]
    apply l2iBonds_ex r
    cases ei : l2i i with
    | mk n0 l0 f0 =>
      simp only [I1.ned, I1.lok, I1.fork]
      rcases h with h | h | ⟨e, he, hx⟩
      · exact Or.inl (hQ _ _ _ _ h (kle_uniOrd_r n0 ned) fun x hx => (HoonSet.mem_uni lok l0 x).2 (Or.inl hx))
      · exact Or.inr (Or.inl (I1.exF_append_r f0 fk h))
      · rcases List.mem_cons.1 he with rfl | he
        · rw [ei, I1.Ex] at hx
          rcases hx with hx | hx
          · exact Or.inl (hQ _ _ _ _ hx (kle_uniOrd_l n0 ned) fun x hx => (HoonSet.mem_uni lok l0 x).2 (Or.inr hx))
          · exact Or.inr (Or.inl (I1.exF_append_l f0 fk hx))
        · exact Or.inr (Or.inr ⟨e, he, hx⟩)

variable {s : Sure S} (hQ0 : Q (needToOrd s.ned) s.lok)
include hQ0

mutual
/-- **`+lazy-to-inter1` puts every node of the lazy need under one of its nodes.** -/
theorem l2i_ex : ∀ laz : Lazy S, (s = laz.sure ∨ ∃ e ∈ entries laz, e.2.sure = s) → I1.Ex Q (l2i laz)
  | Lazy.mk s0 f b, h => by
    rw [l2i]
    apply l2iBonds_ex hQ
    rcases h with h | ⟨e, he, hs⟩
    · simp only [Lazy.sure] at h
      subst h
      exact Or.inl hQ0
    · rw [entries, List.mem_append] at he
      rcases he with he | he
      · exact Or.inr (Or.inr (l2iB_ex b ⟨e, he, hs⟩))
      · exact Or.inr (Or.inl (l2iF_ex f ⟨e, he, hs⟩))
theorem l2iF_ex : ∀ f : List ((Nat × Lazy S) × (Nat × Lazy S)),
    (∃ e ∈ forkEntries f, e.2.sure = s) → I1.ExF Q (l2iForks f)
  | [], ⟨e, he, _⟩ => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: r, ⟨e, he, hs⟩ => by
    rw [l2iForks, I1.ExF]
    rw [forkEntries] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with ((rfl | he) | (rfl | he)) | he
    · exact Or.inl (l2i_ex y (Or.inl hs.symm))
    · exact Or.inl (l2i_ex y (Or.inr ⟨e, he, hs⟩))
    · exact Or.inr (Or.inl (l2i_ex n (Or.inl hs.symm)))
    · exact Or.inr (Or.inl (l2i_ex n (Or.inr ⟨e, he, hs⟩)))
    · exact Or.inr (Or.inr (l2iF_ex r ⟨e, he, hs⟩))
theorem l2iB_ex : ∀ b : List (Nat × Lazy S), (∃ e ∈ bondEntries b, e.2.sure = s) → ∃ e ∈ b, I1.Ex Q (l2i e.2)
  | [], ⟨e, he, _⟩ => by simp [bondEntries] at he
  | (o, l) :: r, ⟨e, he, hs⟩ => by
    rw [bondEntries] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with (rfl | he) | he
    · exact ⟨(o, l), List.mem_cons_self, l2i_ex l (Or.inl hs.symm)⟩
    · exact ⟨(o, l), List.mem_cons_self, l2i_ex l (Or.inr ⟨e, he, hs⟩)⟩
    · obtain ⟨e', he', hx⟩ := l2iB_ex r ⟨e, he, hs⟩
      exact ⟨e', List.mem_cons_of_mem _ he', hx⟩
end

end l2i

/-- **What the collapse knows of a node**: its need, and every look outside the cape as the trap
of `+sure-of` made it in a normal shape. -/
def KnowsNode (less : Cape) (s : Sure S) (z : NeedOrd) : Prop :=
  KLe (needToOrd s.ned) z ∧ ∀ axe ∈ HoonSet.toList s.lok, axeInLessCape axe less = some false →
    ∃ Y, ordNormal Y = true ∧ KLe (sureLook axe Y) z

theorem knowsNode_up {less : Cape} {s : Sure S} {x y : NeedOrd} (h : KnowsNode less s x) (hxy : KLe x y) :
    KnowsNode less s y :=
  ⟨kle_trans h.1 hxy, fun axe hax hc => by
    obtain ⟨Y, hY, hk⟩ := h.2 axe hax hc
    exact ⟨Y, hY, kle_trans hk hxy⟩⟩

/-- **`+shape-collapse` knows every node of the lazy need** (its root, every fork's branches and
every bond, at any depth), from the normality of `+lazy-to-inter1`'s shapes. -/
theorem knowsNode_shapeColT {laz : Lazy S} {less : Cape} {ord : NeedOrd} (h : shapeColT laz less = some ord)
    (hI : I1.AllN (fun n => ordNormal n = true) (l2i laz)) {s : Sure S}
    (hs : s = laz.sure ∨ ∃ e ∈ entries laz, e.2.sure = s) : KnowsNode less s ord := by
  have h1 : I1.Ex (fun n l => KLe (needToOrd s.ned) n ∧ ∀ x ∈ HoonSet.toList s.lok, x ∈ HoonSet.toList l) (l2i laz) :=
    l2i_ex (fun n l n' l' hq hk hl => ⟨kle_trans hq.1 hk, fun x hx => hl x (hq.2 x hx)⟩)
      ⟨kle_refl _, fun x hx => hx⟩ laz hs
  have h2 := I1.ex_and _ h1 hI
  rw [shapeColT_eq] at h
  cases e : i12 less (l2i laz) with
  | none => rw [e] at h; cases h
  | some intr =>
    rw [e] at h
    simp only [Option.bind_some] at h
    unfold inter2Collapse at h
    cases ef : fixLoop less (fixFuel intr) intr with
    | none => rw [ef] at h; cases h
    | some fix =>
      rw [ef] at h
      simp only [Option.bind_some] at h
      have h3 := i12_ex less (l2i laz) intr e h2
      refine orig_ex less (P := KnowsNode less s) (fun x y hx hxy => knowsNode_up hx hxy) intr fix ord h
        (I2.ex_mono (fun z hz => ?_) intr h3)
      obtain ⟨n, l, ⟨⟨hk, hl⟩, hn⟩, ez⟩ := hz
      obtain ⟨k1, k2⟩ := sureOfS_kle less _ n z ez hn
      exact ⟨kle_trans hk k1, fun axe hax hc => k2 axe (hl axe hax) hc⟩

/-- **`CovNode` at every node, from the collapse** (track C1): where `+shape-collapse` answers `ord`
and `+need-ord-alloc-regs` allocates `nedF` for it, `+coerce-lazy`'s `sure-loop` is covered at every
node of the lazy need.  What is asked: the sure needs of the nodes are normal (no
`[[%none ~] [%none ~]]`), and so are the shapes of `+lazy-to-inter1` (both hold at the `%done` run:
`Compiler.covNode_of_run`). -/
theorem covNode_of_collapse {laz : Lazy S} {less : Cape} {ord : NeedOrd} (h : shapeColT laz less = some ord)
    (hI : I1.AllN (fun n => ordNormal n = true) (l2i laz))
    (hN : Nodes (fun _ s => ordNormal (needToOrd s.ned) = true) 0 laz)
    {nedF : Need} {g g2 : Gen Map} (hA : needOrdAllocRegs ord g = some (nedF, g2)) :
    Nodes (fun _ s => CovNode Map nedF less s) 0 laz := by
  have ho := needOrdAllocRegs_ord ord g g2 nedF hA
  have one : ∀ s : Sure S, (s = laz.sure ∨ ∃ e ∈ entries laz, e.2.sure = s) → ordNormal (needToOrd s.ned) = true →
      CovNode Map nedF less s := by
    intro s hs hn
    have k := knowsNode_shapeColT h hI hs
    rw [← ho] at k
    exact covNode_of_kle hn k.1 k.2
  exact ⟨one _ (Or.inl rfl) hN.1, fun e he => one _ (Or.inr ⟨e, he, rfl⟩) (hN.2 e he)⟩

#check @covNode_of_collapse
#check @knowsNode_shapeColT
#check @covNode_of_kle
#check @KLe
#print axioms covNode_of_collapse

end Comp
end SkaModel
end Formalization
