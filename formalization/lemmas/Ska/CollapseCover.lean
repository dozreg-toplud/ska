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

end Comp
end SkaModel
end Formalization
