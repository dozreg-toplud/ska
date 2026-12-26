import proofs.Total.ColBake

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The product of `+shape-collapse` is above every node of its tree

`+coerce-sure` (Hoon `++  coerce-sure`, the loop `sure-loop`) meets the need of every entry from the registers of
the collapsed shape.  Its crash `?>  ?=(^ up)` is reached when the entry wants something where the shape has
nothing and no whole register is above.  What excludes it is that the shape is ABOVE the need of every entry, in
the order `LeO` of `LaxOrd.lean` (under a `%this` or a `%both` anything; under a cell a cell or a `%lax`, part by
part; under `%none` nothing).

This file proves that half on shapes:

* `leO_msgNone`, `leO_msgOrd`: `+msg-need-ord` is above both its arguments;
* `leO_msgFix`: so is `+msg-need-ord-fix-aware`, for every `fix`;
* `orig_cover`: the product of `+inter2-orig` is above the shape of every node of the tree `intr`, whatever the
  tree `fix` (the fixed point matters to the termination and to what the product splits, not to this);
* `leO_laxOut`: `+lax-out` with `&` keeps what is below.

All for shapes in normal form (`NormO`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## 1. `+msg-need-ord` -/

theorem normO_msgNone {x : NeedOrd} (less : Cape) (h : NormO x) : NormO (msgNone x less) :=
  (dn_msgNone x less (ordDepth x) ⟨h, Nat.le_refl _⟩).1

theorem normO_msgOrd {a b : NeedOrd} (less : Cape) (ha : NormO a) (hb : NormO b) : NormO (msgOrd a b less) :=
  (dn_msgOrd a b less (max (ordDepth a) (ordDepth b)) ⟨ha, Nat.le_max_left _ _⟩ ⟨hb, Nat.le_max_right _ _⟩).1

theorem normO_hed {a : NeedOrd} (h : NormO a) : NormO (ordHed a) := by
  cases a with
  | none => trivial
  | this => trivial
  | pair p q => exact h.2.1
  | both p q => exact h.1
  | lax p q => exact h.1

theorem normO_tel {a : NeedOrd} (h : NormO a) : NormO (ordTel a) := by
  cases a with
  | none => trivial
  | this => trivial
  | pair p q => exact h.2.2
  | both p q => exact h.2
  | lax p q => exact h.2

theorem leO_msgCap {t x : NeedOrd} (h : LeO t x) : LeO t (msgCap x) := by
  unfold msgCap
  split
  · exact leO_this t
  · exact h

theorem leO_pair_pair {p q x y : NeedOrd} (hp : LeO p x) (hq : LeO q y) :
    LeO (NeedOrd.pair p q) (NeedOrd.pair x y) := by
  simp only [LeO]; exact ⟨hp, hq⟩

/-- A cell in normal form under the `+cons-need` of what is above its parts. -/
theorem leO_pair_cons {p q x y : NeedOrd} (hn : ¬(p = NeedOrd.none ∧ q = NeedOrd.none)) (hp : LeO p x)
    (hq : LeO q y) : LeO (NeedOrd.pair p q) (consOrd x y) := by
  rw [leO_cons_pair hn hp hq]; exact leO_pair_pair hp hq

theorem leO_msgNone : ∀ (x : NeedOrd) (less : Cape), NormO x → LeO x (msgNone x less)
  | NeedOrd.none, _, _ => by simp only [msgNone]; exact leO_none _
  | NeedOrd.this, _, _ => by simp only [msgNone]; exact leO_this _
  | NeedOrd.lax h t, _, _ => by simp only [msgNone]; exact leO_refl _
  | NeedOrd.pair p q, Cape.cell lh lt, hx => by
    simp only [msgNone]
    exact leO_msgCap (leO_pair_cons hx.1 (leO_msgNone p lh hx.2.1) (leO_msgNone q lt hx.2.2))
  | NeedOrd.pair p q, Cape.yes, _ => leO_this _
  | NeedOrd.pair p q, Cape.no, _ => leO_this _
  | NeedOrd.both p q, Cape.cell lh lt, _ => by
    simp only [msgNone]
    exact leO_msgCap (leO_both _ _ _)
  | NeedOrd.both p q, Cape.yes, _ => leO_this _
  | NeedOrd.both p q, Cape.no, _ => leO_this _

theorem leO_msgOne_pair (s p q : NeedOrd) (less : Cape) (hd : NormO (NeedOrd.pair p q)) :
    LeO (NeedOrd.pair p q) (msgOne s (NeedOrd.pair p q) less) ∧
      (s = NeedOrd.this ∨ s = NeedOrd.none → LeO s (msgOne s (NeedOrd.pair p q) less)) := by
  unfold msgOne
  cases less with
  | yes => exact ⟨leO_this _, fun _ => leO_this _⟩
  | no => exact ⟨leO_this _, fun _ => leO_this _⟩
  | cell lh lt =>
    dsimp only [ordHed, ordTel]
    refine ⟨leO_msgCap ?_, fun hs => leO_msgCap ?_⟩
    · split
      · exact leO_both _ _ _
      · exact leO_pair_cons hd.1 (leO_msgNone p lh hd.2.1) (leO_msgNone q lt hd.2.2)
    · split
      · exact leO_both _ _ _
      · rename_i hc
        rcases hs with rfl | rfl
        · exact absurd (by simp) hc
        · exact leO_none _

theorem leO_msgOne_both (s p q : NeedOrd) (less : Cape) (t : NeedOrd) :
    LeO t (msgOne s (NeedOrd.both p q) less) := by
  unfold msgOne
  cases less with
  | yes => exact leO_this _
  | no => exact leO_this _
  | cell lh lt =>
    dsimp only [ordHed, ordTel]
    apply leO_msgCap
    split
    · exact leO_both _ _ _
    · rename_i hc
      exact absurd (by simp) hc

/-- **`+msg-need-ord` is above both its arguments.** -/
theorem leO_msgOrd : ∀ (a b : NeedOrd) (less : Cape), NormO a → NormO b →
    LeO a (msgOrd a b less) ∧ LeO b (msgOrd a b less) := by
  intro a
  induction a with
  | none =>
    intro b less ha hb
    cases b with
    | none => rw [msgOrd.eq_def, ite_eq_left rfl]; exact ⟨leO_none _, leO_none _⟩
    | this => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact ⟨leO_none _, leO_refl _⟩
    | pair p q =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_none _, (leO_msgOne_pair _ p q less hb).1⟩
    | both p q =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_none _, leO_msgOne_both _ p q less _⟩
    | lax p q =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_none _, (leO_uni _ _ (normO_msgNone less ha) hb).1.2.1⟩
  | this =>
    intro b less ha hb
    cases b with
    | none => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact ⟨leO_refl _, leO_none _⟩
    | this => rw [msgOrd.eq_def, ite_eq_left rfl]; exact ⟨leO_refl _, leO_refl _⟩
    | pair p q =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨(leO_msgOne_pair _ p q less hb).2 (Or.inl rfl), (leO_msgOne_pair _ p q less hb).1⟩
    | both p q =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_msgOne_both _ p q less _, leO_msgOne_both _ p q less _⟩
    | lax p q =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_trans (leO_msgNone _ less ha) (leO_uni _ _ (normO_msgNone less ha) hb).1.1,
        (leO_uni _ _ (normO_msgNone less ha) hb).1.2.1⟩
  | pair p q ihp ihq =>
    intro b less ha hb
    cases b with
    | none =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨(leO_msgOne_pair _ p q less ha).1, (leO_msgOne_pair _ p q less ha).2 (Or.inr rfl)⟩
    | this =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨(leO_msgOne_pair _ p q less ha).1, (leO_msgOne_pair _ p q less ha).2 (Or.inl rfl)⟩
    | pair p' q' =>
      by_cases e : NeedOrd.pair p q = NeedOrd.pair p' q'
      · rw [msgOrd.eq_def, ite_eq_left e]; rw [← e]; exact ⟨leO_refl _, leO_refl _⟩
      · rw [msgOrd.eq_def, ite_eq_right e]
        exact ⟨leO_pair_cons ha.1 (ihp p' _ ha.2.1 hb.2.1).1 (ihq q' _ ha.2.2 hb.2.2).1,
          leO_pair_cons hb.1 (ihp p' _ ha.2.1 hb.2.1).2 (ihq q' _ ha.2.2 hb.2.2).2⟩
    | both p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_both _ _ _, leO_both _ _ _⟩
    | lax p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_trans (leO_msgNone _ less ha) (leO_uni _ _ (normO_msgNone less ha) hb).1.1,
        (leO_uni _ _ (normO_msgNone less ha) hb).1.2.1⟩
  | both p q ihp ihq =>
    intro b less ha hb
    cases b with
    | none =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_msgOne_both _ p q less _, leO_msgOne_both _ p q less _⟩
    | this =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_msgOne_both _ p q less _, leO_msgOne_both _ p q less _⟩
    | pair p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_both _ _ _, leO_both _ _ _⟩
    | both p' q' =>
      by_cases e : NeedOrd.both p q = NeedOrd.both p' q'
      · rw [msgOrd.eq_def, ite_eq_left e]; exact ⟨leO_both _ _ _, leO_both _ _ _⟩
      · rw [msgOrd.eq_def, ite_eq_right e]; exact ⟨leO_both _ _ _, leO_both _ _ _⟩
    | lax p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨leO_trans (leO_msgNone _ less ha) (leO_uni _ _ (normO_msgNone less ha) hb).1.1,
        (leO_uni _ _ (normO_msgNone less ha) hb).1.2.1⟩
  | lax p q ihp ihq =>
    intro b less ha hb
    cases b with
    | none =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨(leO_uni _ _ (normO_msgNone less hb) ha).1.2.1, leO_none _⟩
    | this =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨(leO_uni _ _ (normO_msgNone less hb) ha).1.2.1,
        leO_trans (leO_msgNone _ less hb) (leO_uni _ _ (normO_msgNone less hb) ha).1.1⟩
    | pair p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨(leO_uni _ _ (normO_msgNone less hb) ha).1.2.1,
        leO_trans (leO_msgNone _ less hb) (leO_uni _ _ (normO_msgNone less hb) ha).1.1⟩
    | both p' q' =>
      rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]
      exact ⟨(leO_uni _ _ (normO_msgNone less hb) ha).1.2.1,
        leO_trans (leO_msgNone _ less hb) (leO_uni _ _ (normO_msgNone less hb) ha).1.1⟩
    | lax p' q' =>
      by_cases e : NeedOrd.lax p q = NeedOrd.lax p' q'
      · rw [msgOrd.eq_def, ite_eq_left e]; rw [← e]; exact ⟨leO_refl _, leO_refl _⟩
      · rw [msgOrd.eq_def, ite_eq_right e]
        have i1 := ihp p' (capeHed less) ha.1 hb.1
        have i2 := ihq q' (capeTel less) ha.2 hb.2
        simp only [LeO]
        exact ⟨⟨i1.1, i2.1⟩, ⟨i1.2, i2.2⟩⟩

/-! ## 2. `+msg-need-ord-fix-aware` -/

/-- `msgFix` away from `%lax` and from two equal shapes: the cases of `fix`. -/
theorem msgFix_plain {a b : NeedOrd} (fix : NeedOrd) (less : Cape) (hne : a ≠ b)
    (ha : ∀ h t, a ≠ NeedOrd.lax h t) (hb : ∀ h t, b ≠ NeedOrd.lax h t) :
    msgFix a b fix less =
      match fix with
      | NeedOrd.this => msgOrd a b less
      | NeedOrd.none => msgOrd a b less
      | NeedOrd.lax _ _ => msgOrd a b less
      | NeedOrd.pair fh ft =>
        if a = NeedOrd.none ∧ b = NeedOrd.pair fh ft then b else
        if b = NeedOrd.none ∧ a = NeedOrd.pair fh ft then a else
        fixEnd (ordWhole a || ordWhole b)
          (consOrd (msgFix (ordHed a) (ordHed b) fh (capeHed less))
            (msgFix (ordTel a) (ordTel b) ft (capeTel less)))
      | NeedOrd.both fh ft =>
        if a = NeedOrd.none ∧ b = NeedOrd.both fh ft then b else
        if b = NeedOrd.none ∧ a = NeedOrd.both fh ft then a else
        fixEnd (ordWhole a || ordWhole b)
          (consOrd (msgFix (ordHed a) (ordHed b) fh (capeHed less))
            (msgFix (ordTel a) (ordTel b) ft (capeTel less))) := by
  rw [msgFix.eq_def a b fix less, ite_eq_right hne]
  cases a <;> cases b <;> first | rfl | exact absurd rfl (ha _ _) | exact absurd rfl (hb _ _)

theorem leO_fixEnd {a X Y : NeedOrd} (w : Bool) (ha : NormO a) (hl : ∀ h t, a ≠ NeedOrd.lax h t)
    (hw : ordWhole a = true → w = true) (hX : LeO (ordHed a) X) (hY : LeO (ordTel a) Y) :
    LeO a (fixEnd w (consOrd X Y)) := by
  cases a with
  | none => exact leO_none _
  | this =>
    have e : w = true := hw rfl
    subst e
    unfold fixEnd; split <;> simp
  | both h t =>
    have e : w = true := hw rfl
    subst e
    unfold fixEnd; split <;> simp
  | pair p q =>
    rw [leO_cons_pair ha.1 hX hY]
    cases w with
    | true => simp [fixEnd]
    | false => simp only [fixEnd]; exact leO_pair_pair hX hY
  | lax h t => exact absurd rfl (hl h t)

theorem normO_fixEnd {X Y : NeedOrd} (w : Bool) (hX : NormO X) (hY : NormO Y) :
    NormO (fixEnd w (consOrd X Y)) := by
  unfold consOrd
  split
  · cases w <;> simp [fixEnd, NormO]
  · rename_i hn
    cases w
    · simp only [fixEnd]; exact ⟨hn, hX, hY⟩
    · simp only [fixEnd]; exact ⟨hX, hY⟩

/-- **`+msg-need-ord-fix-aware` is above both its arguments**, for every `fix`, and in normal form. -/
theorem leO_msgFix : ∀ (n : Nat) (a b fix : NeedOrd) (less : Cape), ordWt fix + ordWt a + ordWt b ≤ n →
    NormO a → NormO b →
    LeO a (msgFix a b fix less) ∧ LeO b (msgFix a b fix less) ∧ NormO (msgFix a b fix less) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b fix less hn ha hb
    by_cases e : a = b
    · subst e
      rw [msgFix.eq_def a a fix less, ite_eq_left rfl]
      exact ⟨leO_refl _, leO_refl _, ha⟩
    · by_cases hla : ∃ h t, a = NeedOrd.lax h t
      · obtain ⟨h, t, rfl⟩ := hla
        by_cases hlb : ∃ h' t', b = NeedOrd.lax h' t'
        · obtain ⟨h', t', rfl⟩ := hlb
          have r : msgFix (NeedOrd.lax h t) (NeedOrd.lax h' t') fix less =
              NeedOrd.lax (msgFix h h' (ordHed fix) (capeHed less)) (msgFix t t' (ordTel fix) (capeTel less)) := by
            rw [msgFix.eq_def (NeedOrd.lax h t) (NeedOrd.lax h' t') fix less, ite_eq_right e]
          have hh := ordHed_wt_le fix
          have ht := ordTel_wt_le fix
          have i1 := ih (ordWt (ordHed fix) + ordWt h + ordWt h') (by simp only [ordWt] at hn; omega)
            h h' (ordHed fix) (capeHed less) (Nat.le_refl _) ha.1 hb.1
          have i2 := ih (ordWt (ordTel fix) + ordWt t + ordWt t') (by simp only [ordWt] at hn; omega)
            t t' (ordTel fix) (capeTel less) (Nat.le_refl _) ha.2 hb.2
          rw [r]
          simp only [LeO, NormO]
          exact ⟨⟨i1.1, i2.1⟩, ⟨i1.2.1, i2.2.1⟩, ⟨i1.2.2, i2.2.2⟩⟩
        · have r : msgFix (NeedOrd.lax h t) b fix less =
              uniOrd (msgFix NeedOrd.none b fix less) (NeedOrd.lax h t) := by
            rw [msgFix.eq_def (NeedOrd.lax h t) b fix less, ite_eq_right e]
            cases b <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hlb
          have i := ih (ordWt fix + ordWt NeedOrd.none + ordWt b) (by simp only [ordWt] at hn ⊢; omega)
            NeedOrd.none b fix less (Nat.le_refl _) trivial hb
          have hu := leO_uni (msgFix NeedOrd.none b fix less) (NeedOrd.lax h t) i.2.2 ha
          rw [r]
          exact ⟨hu.1.2.1, leO_trans i.2.1 hu.1.1, hu.1.2.2⟩
      · have hla' : ∀ h t, a ≠ NeedOrd.lax h t := fun h t e' => hla ⟨h, t, e'⟩
        by_cases hlb : ∃ h' t', b = NeedOrd.lax h' t'
        · obtain ⟨h', t', rfl⟩ := hlb
          have r : msgFix a (NeedOrd.lax h' t') fix less =
              uniOrd (msgFix NeedOrd.none a fix less) (NeedOrd.lax h' t') := by
            rw [msgFix.eq_def a (NeedOrd.lax h' t') fix less, ite_eq_right e]
            cases a <;> first | rfl | exact absurd rfl (hla' _ _)
          have i := ih (ordWt fix + ordWt NeedOrd.none + ordWt a) (by simp only [ordWt] at hn ⊢; omega)
            NeedOrd.none a fix less (Nat.le_refl _) trivial ha
          have hu := leO_uni (msgFix NeedOrd.none a fix less) (NeedOrd.lax h' t') i.2.2 hb
          rw [r]
          exact ⟨leO_trans i.2.1 hu.1.1, hu.1.2.1, hu.1.2.2⟩
        · have hlb' : ∀ h t, b ≠ NeedOrd.lax h t := fun h t e' => hlb ⟨h, t, e'⟩
          rw [msgFix_plain fix less e hla' hlb']
          have hha := ordHed_wt_le a
          have hhb := ordHed_wt_le b
          have hta := ordTel_wt_le a
          have htb := ordTel_wt_le b
          cases fix with
          | this => exact ⟨(leO_msgOrd a b less ha hb).1, (leO_msgOrd a b less ha hb).2, normO_msgOrd less ha hb⟩
          | none => exact ⟨(leO_msgOrd a b less ha hb).1, (leO_msgOrd a b less ha hb).2, normO_msgOrd less ha hb⟩
          | lax _ _ =>
            exact ⟨(leO_msgOrd a b less ha hb).1, (leO_msgOrd a b less ha hb).2, normO_msgOrd less ha hb⟩
          | pair fh ft =>
            dsimp only
            split
            · rename_i c; obtain ⟨rfl, rfl⟩ := c; exact ⟨leO_none _, leO_refl _, hb⟩
            · split
              · rename_i c; obtain ⟨rfl, rfl⟩ := c; exact ⟨leO_refl _, leO_none _, ha⟩
              · have i1 := ih (ordWt fh + ordWt (ordHed a) + ordWt (ordHed b))
                  (by simp only [ordWt] at hn; omega) (ordHed a) (ordHed b) fh (capeHed less) (Nat.le_refl _)
                  (normO_hed ha) (normO_hed hb)
                have i2 := ih (ordWt ft + ordWt (ordTel a) + ordWt (ordTel b))
                  (by simp only [ordWt] at hn; omega) (ordTel a) (ordTel b) ft (capeTel less) (Nat.le_refl _)
                  (normO_tel ha) (normO_tel hb)
                exact ⟨leO_fixEnd _ ha hla' (fun h => by simp [h]) i1.1 i2.1,
                  leO_fixEnd _ hb hlb' (fun h => by simp [h]) i1.2.1 i2.2.1, normO_fixEnd _ i1.2.2 i2.2.2⟩
          | both fh ft =>
            dsimp only
            split
            · rename_i c; obtain ⟨rfl, rfl⟩ := c; exact ⟨leO_none _, leO_refl _, hb⟩
            · split
              · rename_i c; obtain ⟨rfl, rfl⟩ := c; exact ⟨leO_refl _, leO_none _, ha⟩
              · have i1 := ih (ordWt fh + ordWt (ordHed a) + ordWt (ordHed b))
                  (by simp only [ordWt] at hn; omega) (ordHed a) (ordHed b) fh (capeHed less) (Nat.le_refl _)
                  (normO_hed ha) (normO_hed hb)
                have i2 := ih (ordWt ft + ordWt (ordTel a) + ordWt (ordTel b))
                  (by simp only [ordWt] at hn; omega) (ordTel a) (ordTel b) ft (capeTel less) (Nat.le_refl _)
                  (normO_tel ha) (normO_tel hb)
                exact ⟨leO_fixEnd _ ha hla' (fun h => by simp [h]) i1.1 i2.1,
                  leO_fixEnd _ hb hlb' (fun h => by simp [h]) i1.2.1 i2.2.1, normO_fixEnd _ i1.2.2 i2.2.2⟩

/-! ## 3. `+inter2-orig` -/

mutual
/-- Some node of the tree has a shape with `Q`. -/
def anyI (Q : NeedOrd → Prop) : I2 → Prop
  | I2.mk s f => Q s ∨ anyF Q f
def anyF (Q : NeedOrd → Prop) : List (I2 × I2) → Prop
  | [] => False
  | (y, n) :: r => anyI Q y ∨ anyI Q n ∨ anyF Q r
end

mutual
/-- **The product of `+inter2-orig` is above the shape of every node of `intr`**, and in normal form. -/
theorem orig_cover (less : Cape) : ∀ (t f : I2) (o : NeedOrd), allI NormO t → orig less t f = some o →
    NormO o ∧ ∀ x, anyI (fun s => LeO x s) t → LeO x o
  | I2.mk s fk, I2.mk fs ffk, o, h, e => by
    rw [allI] at h; rw [orig] at e
    obtain ⟨hn, ha, hf⟩ := origLoop_cover less fs fk ffk s o h.1 h.2 e
    refine ⟨hn, fun x hx => ?_⟩
    rw [anyI] at hx
    rcases hx with hx | hx
    · exact leO_trans hx ha
    · exact hf x hx
theorem origLoop_cover (less : Cape) (fs : NeedOrd) : ∀ (fk ffk : List (I2 × I2)) (acc o : NeedOrd),
    NormO acc → allF NormO fk → origLoop less fs fk ffk acc = some o →
    NormO o ∧ LeO acc o ∧ ∀ x, anyF (fun s => LeO x s) fk → LeO x o
  | [], _, acc, o, hn, _, e => by
    rw [origLoop] at e
    cases e
    exact ⟨hn, leO_refl _, fun x hx => by rw [anyF] at hx; exact hx.elim⟩
  | (_, _) :: _, [], _, _, _, _, e => by rw [origLoop] at e; cases e
  | (y, n) :: r, (fy, fn) :: fr, acc, o, hn, hf, e => by
    rw [allF] at hf; rw [origLoop] at e
    cases hy : orig less y fy with
    | none => rw [hy] at e; cases e
    | some oy =>
      cases hnn : orig less n fn with
      | none => rw [hy, hnn] at e; cases e
      | some on =>
        rw [hy, hnn] at e
        change origLoop less fs r fr (uniOrd acc (msgFix oy on fs less)) = some o at e
        obtain ⟨ny, cy⟩ := orig_cover less y fy oy hf.1 hy
        obtain ⟨nn, cn⟩ := orig_cover less n fn on hf.2.1 hnn
        obtain ⟨m1, m2, m3⟩ := leO_msgFix _ oy on fs less (Nat.le_refl _) ny nn
        have hu := leO_uni acc (msgFix oy on fs less) hn m3
        obtain ⟨hno, hao, hro⟩ := origLoop_cover less fs r fr _ o hu.1.2.2 hf.2.2 e
        refine ⟨hno, leO_trans hu.1.1 hao, fun x hx => ?_⟩
        rw [anyF] at hx
        rcases hx with hx | hx | hx
        · exact leO_trans (leO_trans (leO_trans (cy x hx) m1) hu.1.2.1) hao
        · exact leO_trans (leO_trans (leO_trans (cn x hx) m2) hu.1.2.1) hao
        · exact hro x hx
end

/-! ## 4. `+lax-out` -/

theorem laxOut_ne_none : ∀ (s : NeedOrd), NormO s → s ≠ NeedOrd.none → laxOut true s ≠ NeedOrd.none
  | NeedOrd.none, _, h => absurd rfl h
  | NeedOrd.this, _, _ => by simp [laxOut]
  | NeedOrd.lax _ _, _, _ => by simp [laxOut]
  | NeedOrd.both h t, _, _ => by
    simp only [laxOut]; unfold uniBoth; split <;> simp
  | NeedOrd.pair p q, hs, _ => by
    simp only [laxOut]
    unfold consOrd
    by_cases hp : p = NeedOrd.none
    · have hq : q ≠ NeedOrd.none := fun e => hs.1 ⟨hp, e⟩
      rw [ite_eq_right (fun c => laxOut_ne_none q hs.2.2 hq c.2)]
      simp
    · rw [ite_eq_right (fun c => laxOut_ne_none p hs.2.1 hp c.1)]
      simp

/-- **`+lax-out` with `&` keeps what is below a shape in normal form.** -/
theorem leO_laxOut : ∀ (s t : NeedOrd), NormO s → LeO t s → LeO t (laxOut true s)
  | NeedOrd.none, t, _, h => by rw [leO_of_none h]; exact leO_none _
  | NeedOrd.this, t, _, _ => by simp [laxOut]
  | NeedOrd.lax _ _, t, _, _ => by simp [laxOut]
  | NeedOrd.both h u, t, _, _ => by simp only [laxOut]; exact leO_uniBoth _ _ _
  | NeedOrd.pair sp sq, t, hs, h => by
    have hc : consOrd (laxOut true sp) (laxOut true sq) = NeedOrd.pair (laxOut true sp) (laxOut true sq) := by
      unfold consOrd
      rw [ite_eq_right]
      rintro ⟨c1, c2⟩
      by_cases hp : sp = NeedOrd.none
      · exact laxOut_ne_none sq hs.2.2 (fun e => hs.1 ⟨hp, e⟩) c2
      · exact laxOut_ne_none sp hs.2.1 hp c1
    simp only [laxOut]
    rw [hc]
    cases t with
    | none => exact leO_none _
    | this => simp [LeO] at h
    | both a b => simp [LeO] at h
    | pair tp tq =>
      simp only [LeO] at h ⊢
      exact ⟨leO_laxOut sp tp hs.2.1 h.1, leO_laxOut sq tq hs.2.2 h.2⟩
    | lax tp tq =>
      simp only [LeO] at h ⊢
      exact ⟨leO_laxOut sp tp hs.2.1 h.1, leO_laxOut sq tq hs.2.2 h.2⟩

end Formalization.SkaModel.Total
