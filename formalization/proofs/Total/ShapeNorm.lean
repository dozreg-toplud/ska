import proofs.Total.MsgLore

/-! # Strictly normal shapes, and `+msg-need-ord` with `%none` or `%this` on one side

Facts about shapes alone, with no state of a compile: the laws of the sweep loop (`MsgKept.lean`, `HeldKept.lean`,
`SweepEnds.lean`) and the laws of `finish` (`PesShape.lean`, `ColDone.lean`) both stand on them.

* `SNormO`: a strictly normal shape; `NoLaxO`: a shape with no `%lax`;
* `msgNone_none`, `msgNone_norm`: `msgNone` of a strictly normal shape is strictly normal, and `%none` only at
  `%none`;
* `msgOrd_none_r`, `msgOrd_none_l`, `msgOrd_this_l`: `+msg-need-ord` with `%none` or `%this` on one side is
  `msgNone` or `msgOne`. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-! ## Normal shapes -/

/-- A strictly normal shape: no `%lax`, no cell and no `%both` of two `%none` (`NormO` of `LaxOrd.lean` allows a
`%lax` and a `%both` of two `%none`). -/
def SNormO : NeedOrd → Prop
  | NeedOrd.pair p q => ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) ∧ SNormO p ∧ SNormO q
  | NeedOrd.both p q => ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) ∧ SNormO p ∧ SNormO q
  | NeedOrd.lax _ _ => False
  | _ => True

/-- A shape with no `%lax`. -/
def NoLaxO : NeedOrd → Prop
  | NeedOrd.pair p q => NoLaxO p ∧ NoLaxO q
  | NeedOrd.both p q => NoLaxO p ∧ NoLaxO q
  | NeedOrd.lax _ _ => False
  | _ => True

theorem snormO_noLaxO : ∀ n : NeedOrd, SNormO n → NoLaxO n
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => trivial
  | NeedOrd.lax _ _, h => by simp only [SNormO] at h
  | NeedOrd.pair p q, h => by
    simp only [SNormO] at h
    exact ⟨snormO_noLaxO p h.2.1, snormO_noLaxO q h.2.2⟩
  | NeedOrd.both p q, h => by
    simp only [SNormO] at h
    exact ⟨snormO_noLaxO p h.2.1, snormO_noLaxO q h.2.2⟩

/-! ## `msgNone`, `msgOne` -/

theorem consOrd_none {a b : NeedOrd} (h : consOrd a b = NeedOrd.none) : a = NeedOrd.none ∧ b = NeedOrd.none := by
  unfold consOrd at h
  split at h
  · assumption
  · cases h

theorem consOrd_pair {a b : NeedOrd} (h : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none)) :
    consOrd a b = NeedOrd.pair a b := by
  unfold consOrd
  rw [ite_eq_right h]

/-- `msgNone` of a normal shape is `%none` only at `%none`. -/
theorem msgNone_none : ∀ (d : NeedOrd) (less : Lore), SNormO d → msgNone d less = NeedOrd.none → d = NeedOrd.none
  | NeedOrd.none, _, _, _ => rfl
  | NeedOrd.this, _, _, h => by simp [msgNone] at h
  | NeedOrd.lax _ _, _, hd, _ => by simp only [SNormO] at hd
  | NeedOrd.pair p q, less, hd, h => by
    simp only [SNormO] at hd
    cases hf : less.flat with
    | false =>
      rw [msgNone_pair_split p q hf] at h
      rcases msgCapL_cases less (consOrd (msgNone p less.hed) (msgNone q less.tel)) with c | c
      · rw [c] at h; cases h
      · rw [c] at h
        obtain ⟨c1, c2⟩ := consOrd_none h
        exact absurd ⟨msgNone_none p less.hed hd.2.1 c1, msgNone_none q less.tel hd.2.2 c2⟩ hd.1
    | true => rw [msgNone_pair_flat p q hf] at h; cases h
  | NeedOrd.both p q, less, hd, h => by
    cases hf : less.flat with
    | false =>
      rw [msgNone_both_split p q hf] at h
      rcases msgCapL_cases less (NeedOrd.both (msgNone p less.hed) (msgNone q less.tel)) with c | c <;>
        (rw [c] at h; cases h)
    | true => rw [msgNone_both_flat p q hf] at h; cases h

/-- `msgNone` of a normal shape is normal. -/
theorem msgNone_norm : ∀ (d : NeedOrd) (less : Lore), SNormO d → SNormO (msgNone d less)
  | NeedOrd.none, _, _ => trivial
  | NeedOrd.this, _, _ => trivial
  | NeedOrd.lax _ _, _, hd => by simp only [SNormO] at hd
  | NeedOrd.pair p q, less, hd => by
    have hd' := hd
    simp only [SNormO] at hd'
    cases hf : less.flat with
    | false =>
      rw [msgNone_pair_split p q hf]
      rcases msgCapL_cases less (consOrd (msgNone p less.hed) (msgNone q less.tel)) with c | c
      · rw [c]; trivial
      · rw [c]
        have hne : ¬ (msgNone p less.hed = NeedOrd.none ∧ msgNone q less.tel = NeedOrd.none) := fun e =>
          hd'.1 ⟨msgNone_none p less.hed hd'.2.1 e.1, msgNone_none q less.tel hd'.2.2 e.2⟩
        rw [consOrd_pair hne]
        simp only [SNormO]
        exact ⟨hne, msgNone_norm p less.hed hd'.2.1, msgNone_norm q less.tel hd'.2.2⟩
    | true => rw [msgNone_pair_flat p q hf]; trivial
  | NeedOrd.both p q, less, hd => by
    have hd' := hd
    simp only [SNormO] at hd'
    cases hf : less.flat with
    | false =>
      rw [msgNone_both_split p q hf]
      rcases msgCapL_cases less (NeedOrd.both (msgNone p less.hed) (msgNone q less.tel)) with c | c
      · rw [c]; trivial
      · rw [c]
        simp only [SNormO]
        exact ⟨fun e => hd'.1 ⟨msgNone_none p less.hed hd'.2.1 e.1, msgNone_none q less.tel hd'.2.2 e.2⟩,
          msgNone_norm p less.hed hd'.2.1, msgNone_norm q less.tel hd'.2.2⟩
    | true => rw [msgNone_both_flat p q hf]; trivial

/-- A cell or a `%both`. -/
def CelO : NeedOrd → Prop
  | NeedOrd.pair _ _ => True
  | NeedOrd.both _ _ => True
  | _ => False

/-- `msgOne` with `%none` on a cell or a `%both` is `msgNone` of it. -/
theorem msgOne_none (d : NeedOrd) (hc : CelO d) (less : Lore) : msgOne NeedOrd.none d less = msgNone d less := by
  cases d with
  | pair p q => cases hf : less.flat <;> simp [msgOne, msgNone, ordHed, ordTel, hf]
  | both p q => cases hf : less.flat <;> simp [msgOne, msgNone, ordHed, ordTel, hf]
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

/-! ## `+msg-need-ord` with `%none` or `%this` on one side -/

theorem msgOrd_none_r (n : NeedOrd) (hn : SNormO n) (less : Lore) : msgOrd n NeedOrd.none less = msgNone n less := by
  cases n with
  | none => simp [msgOrd, msgNone]
  | this => simp [msgOrd, msgNone]
  | lax a b => simp only [SNormO] at hn
  | pair p q => rw [← msgOne_none (NeedOrd.pair p q) trivial]; simp [msgOrd]
  | both p q => rw [← msgOne_none (NeedOrd.both p q) trivial]; simp [msgOrd]

theorem msgOrd_none_l (o : NeedOrd) (ho : SNormO o) (less : Lore) : msgOrd NeedOrd.none o less = msgNone o less := by
  cases o with
  | none => simp [msgOrd, msgNone]
  | this => simp [msgOrd, msgNone]
  | lax a b => simp only [SNormO] at ho
  | pair p q => rw [← msgOne_none (NeedOrd.pair p q) trivial]; simp [msgOrd]
  | both p q => rw [← msgOne_none (NeedOrd.both p q) trivial]; simp [msgOrd]

theorem msgOrd_this_l (o : NeedOrd) (hc : CelO o) (less : Lore) :
    msgOrd NeedOrd.this o less = msgOne NeedOrd.this o less := by
  cases o with
  | pair p q => simp [msgOrd]
  | both p q => simp [msgOrd]
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

end Formalization.SkaModel.Total
