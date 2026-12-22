import lemmas.Total.FinPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PES-W) of what `+msg-need-ord-kept` returns (track TOT, run nine, 2026-12-20)

`msgOrdKept_pesW`: the shape `np` that `+msg-need-ord-kept` (Hoon 7511) makes of the shape of a need `ned` and a
previous shape meets (PES-W) against `ned`, the relation under which the walk of `+coerce-soft` returns
(`lemmas/Total/FinPes.lean`), when the need and the previous shape are NORMAL: no `%lax`, no cell and no `%both`
of two `%none` (`SNormN`, `SNormO`).

* `bakeGo_norm`: the need that `+bake-need` returns is normal (its cells are made by `+cons-need`, and a `%both`
  stays one only over a cell);
* `pesW_norm`: a shape with (PES-W) against some need is normal, so the shapes that `+msg-need-ord-kept` returns
  are normal ones again.

The cases of `+msg-need-ord-kept` and why `+coerce-soft` accepts each: the previous shape takes the place whole
(`%this`: always accepted); one side is `%none` (the other side with its cells cut to `%this` where the sock is
not a cell or the split is over `split-max`, `msgNone`: a `%this` over a part of the need, or the need's own
cell); the new shape is `%this` over a cell of the previous one (`%both` or `%this`, never a bare cell, which the
walk would crash on at 6696); two cells or `%both`, part by part. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

/-! ## Normal shapes and needs -/

/-- A strictly normal shape: no `%lax`, no cell and no `%both` of two `%none` (`NormO` of `LaxOrd.lean` allows a
`%lax` and a `%both` of two `%none`). -/
def SNormO : NeedOrd → Prop
  | NeedOrd.pair p q => ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) ∧ SNormO p ∧ SNormO q
  | NeedOrd.both p q => ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) ∧ SNormO p ∧ SNormO q
  | NeedOrd.lax _ _ => False
  | _ => True

/-- A strictly normal need. -/
def SNormN : Need → Prop
  | Need.pair h t => ¬ (h = Need.none ∧ t = Need.none) ∧ SNormN h ∧ SNormN t
  | Need.both _ h t => ¬ (h = Need.none ∧ t = Need.none) ∧ SNormN h ∧ SNormN t
  | Need.lax _ _ _ _ => False
  | _ => True

theorem snormO_of : ∀ n : Need, SNormN n → SNormO (needToOrd n)
  | Need.none, _ => trivial
  | Need.this _, _ => trivial
  | Need.pair h t, hn => by
    simp only [SNormN] at hn
    simp only [needToOrd, SNormO]
    exact ⟨fun c => hn.1 ⟨needToOrd_none c.1, needToOrd_none c.2⟩, snormO_of h hn.2.1, snormO_of t hn.2.2⟩
  | Need.both _ h t, hn => by
    simp only [SNormN] at hn
    simp only [needToOrd, SNormO]
    exact ⟨fun c => hn.1 ⟨needToOrd_none c.1, needToOrd_none c.2⟩, snormO_of h hn.2.1, snormO_of t hn.2.2⟩
  | Need.lax _ _ _ _, hn => by simp only [SNormN] at hn

theorem snormN_noLax : ∀ n : Need, SNormN n → noLax n = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair h t, hn => by
    simp only [SNormN] at hn
    simp [noLax, snormN_noLax h hn.2.1, snormN_noLax t hn.2.2]
  | Need.both _ h t, hn => by
    simp only [SNormN] at hn
    simp [noLax, snormN_noLax h hn.2.1, snormN_noLax t hn.2.2]
  | Need.lax _ _ _ _, hn => by simp only [SNormN] at hn

/-- A normal shape is accepted against the need `%none`. -/
theorem pesW_none : ∀ np : NeedOrd, SNormO np → PesW np Need.none
  | NeedOrd.none, _ => rfl
  | NeedOrd.this, _ => trivial
  | NeedOrd.lax _ _, h => by simp only [SNormO] at h
  | NeedOrd.pair p q, h => by
    simp only [SNormO] at h
    simp only [PesW]
    exact ⟨h.1, pesW_none p h.2.1, pesW_none q h.2.2⟩
  | NeedOrd.both p q, h => by
    simp only [SNormO] at h
    simp only [PesW]
    exact ⟨h.1, pesW_none p h.2.1, pesW_none q h.2.2⟩

/-- The shape of a normal need is accepted against the need. -/
theorem pesW_self : ∀ ned : Need, SNormN ned → PesW (needToOrd ned) ned
  | Need.none, _ => rfl
  | Need.this _, _ => trivial
  | Need.lax _ _ _ _, h => by simp only [SNormN] at h
  | Need.pair h t, hn => by
    simp only [SNormN] at hn
    simp only [needToOrd, PesW]
    exact ⟨fun c => hn.1 ⟨needToOrd_none c.1, needToOrd_none c.2⟩, pesW_self h hn.2.1, pesW_self t hn.2.2⟩
  | Need.both _ h t, hn => by
    simp only [SNormN] at hn
    simp only [needToOrd, PesW]
    exact ⟨fun c => hn.1 ⟨needToOrd_none c.1, needToOrd_none c.2⟩, pesW_self h hn.2.1, pesW_self t hn.2.2⟩

/-- **A shape with (PES-W) against a need is normal.** -/
theorem pesW_norm : ∀ (np : NeedOrd) (ned : Need), PesW np ned → SNormO np
  | NeedOrd.none, _, _ => trivial
  | NeedOrd.this, _, _ => trivial
  | NeedOrd.lax _ _, _, h => by simp only [PesW] at h
  | NeedOrd.pair p q, ned, h => by
    simp only [PesW] at h
    simp only [SNormO]
    cases ned with
    | none => exact ⟨h.1, pesW_norm p _ h.2.1, pesW_norm q _ h.2.2⟩
    | pair a b => exact ⟨h.1, pesW_norm p _ h.2.1, pesW_norm q _ h.2.2⟩
    | this r => exact h.2.elim
    | both r a b => exact h.2.elim
    | lax gg r a b => exact h.2.elim
  | NeedOrd.both p q, ned, h => by
    simp only [PesW] at h
    simp only [SNormO]
    cases ned with
    | none => exact ⟨h.1, pesW_norm p _ h.2.1, pesW_norm q _ h.2.2⟩
    | this r => exact ⟨h.1, pesW_norm p _ h.2.1, pesW_norm q _ h.2.2⟩
    | pair a b => exact ⟨h.1, pesW_norm p _ h.2.1, pesW_norm q _ h.2.2⟩
    | both r a b => exact ⟨h.1, pesW_norm p _ h.2.1, pesW_norm q _ h.2.2⟩
    | lax gg r a b => exact h.2.elim

/-! ## `msgNone`, `msgOne` -/

theorem msgCap_cases (res : NeedOrd) : msgCap res = NeedOrd.this ∨ msgCap res = res := by
  unfold msgCap
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem consOrd_none {a b : NeedOrd} (h : consOrd a b = NeedOrd.none) : a = NeedOrd.none ∧ b = NeedOrd.none := by
  unfold consOrd at h
  split at h
  · assumption
  · cases h

theorem consOrd_pair {a b : NeedOrd} (h : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none)) :
    consOrd a b = NeedOrd.pair a b := by
  unfold consOrd
  rw [if_neg h]

/-- `msgNone` of a normal shape is `%none` only at `%none`. -/
theorem msgNone_none : ∀ (d : NeedOrd) (less : Cape), SNormO d → msgNone d less = NeedOrd.none → d = NeedOrd.none
  | NeedOrd.none, _, _, _ => rfl
  | NeedOrd.this, _, _, h => by simp [msgNone] at h
  | NeedOrd.lax _ _, _, hd, _ => by simp only [SNormO] at hd
  | NeedOrd.pair p q, less, hd, h => by
    simp only [SNormO] at hd
    cases less with
    | cell lh lt =>
      simp only [msgNone] at h
      rcases msgCap_cases (consOrd (msgNone p lh) (msgNone q lt)) with c | c
      · rw [c] at h; cases h
      · rw [c] at h
        obtain ⟨c1, c2⟩ := consOrd_none h
        exact absurd ⟨msgNone_none p lh hd.2.1 c1, msgNone_none q lt hd.2.2 c2⟩ hd.1
    | no => simp [msgNone] at h
    | yes => simp [msgNone] at h
  | NeedOrd.both p q, less, hd, h => by
    cases less with
    | cell lh lt =>
      simp only [msgNone] at h
      rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with c | c <;> (rw [c] at h; cases h)
    | no => simp [msgNone] at h
    | yes => simp [msgNone] at h

/-- `msgNone` of a normal shape is normal. -/
theorem msgNone_norm : ∀ (d : NeedOrd) (less : Cape), SNormO d → SNormO (msgNone d less)
  | NeedOrd.none, _, _ => trivial
  | NeedOrd.this, _, _ => trivial
  | NeedOrd.lax _ _, _, hd => by simp only [SNormO] at hd
  | NeedOrd.pair p q, less, hd => by
    have hd' := hd
    simp only [SNormO] at hd'
    cases less with
    | cell lh lt =>
      simp only [msgNone]
      rcases msgCap_cases (consOrd (msgNone p lh) (msgNone q lt)) with c | c
      · rw [c]; trivial
      · rw [c]
        have hne : ¬ (msgNone p lh = NeedOrd.none ∧ msgNone q lt = NeedOrd.none) := fun e =>
          hd'.1 ⟨msgNone_none p lh hd'.2.1 e.1, msgNone_none q lt hd'.2.2 e.2⟩
        rw [consOrd_pair hne]
        simp only [SNormO]
        exact ⟨hne, msgNone_norm p lh hd'.2.1, msgNone_norm q lt hd'.2.2⟩
    | no => simp only [msgNone]; trivial
    | yes => simp only [msgNone]; trivial
  | NeedOrd.both p q, less, hd => by
    have hd' := hd
    simp only [SNormO] at hd'
    cases less with
    | cell lh lt =>
      simp only [msgNone]
      rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with c | c
      · rw [c]; trivial
      · rw [c]
        simp only [SNormO]
        exact ⟨fun e => hd'.1 ⟨msgNone_none p lh hd'.2.1 e.1, msgNone_none q lt hd'.2.2 e.2⟩,
          msgNone_norm p lh hd'.2.1, msgNone_norm q lt hd'.2.2⟩
    | no => simp only [msgNone]; trivial
    | yes => simp only [msgNone]; trivial

/-- `msgNone` of the shape of a normal need is accepted against the need: a `%this` over a part, or the need's
own cell. -/
theorem msgNone_pesW : ∀ (ned : Need) (less : Cape), SNormN ned → PesW (msgNone (needToOrd ned) less) ned
  | Need.none, _, _ => rfl
  | Need.this _, _, _ => trivial
  | Need.lax _ _ _ _, _, hn => by simp only [SNormN] at hn
  | Need.pair h t, less, hn => by
    have hn' := hn
    simp only [SNormN] at hn'
    cases less with
    | cell lh lt =>
      simp only [needToOrd, msgNone]
      rcases msgCap_cases (consOrd (msgNone (needToOrd h) lh) (msgNone (needToOrd t) lt)) with c | c
      · rw [c]; trivial
      · rw [c]
        have hne : ¬ (msgNone (needToOrd h) lh = NeedOrd.none ∧ msgNone (needToOrd t) lt = NeedOrd.none) :=
          fun e => hn'.1 ⟨needToOrd_none (msgNone_none _ lh (snormO_of h hn'.2.1) e.1),
            needToOrd_none (msgNone_none _ lt (snormO_of t hn'.2.2) e.2)⟩
        rw [consOrd_pair hne]
        simp only [PesW]
        exact ⟨hne, msgNone_pesW h lh hn'.2.1, msgNone_pesW t lt hn'.2.2⟩
    | no => simp only [needToOrd, msgNone]; trivial
    | yes => simp only [needToOrd, msgNone]; trivial
  | Need.both r h t, less, hn => by
    have hn' := hn
    simp only [SNormN] at hn'
    cases less with
    | cell lh lt =>
      simp only [needToOrd, msgNone]
      rcases msgCap_cases (NeedOrd.both (msgNone (needToOrd h) lh) (msgNone (needToOrd t) lt)) with c | c
      · rw [c]; trivial
      · rw [c]
        simp only [PesW]
        exact ⟨fun e => hn'.1 ⟨needToOrd_none (msgNone_none _ lh (snormO_of h hn'.2.1) e.1),
            needToOrd_none (msgNone_none _ lt (snormO_of t hn'.2.2) e.2)⟩,
          msgNone_pesW h lh hn'.2.1, msgNone_pesW t lt hn'.2.2⟩
    | no => simp only [needToOrd, msgNone]; trivial
    | yes => simp only [needToOrd, msgNone]; trivial

/-- A cell or a `%both`. -/
def CelO : NeedOrd → Prop
  | NeedOrd.pair _ _ => True
  | NeedOrd.both _ _ => True
  | _ => False

/-- `msgOne` with `%none` on a cell or a `%both` is `msgNone` of it. -/
theorem msgOne_none (d : NeedOrd) (hc : CelO d) (less : Cape) : msgOne NeedOrd.none d less = msgNone d less := by
  cases d with
  | pair p q => cases less <;> simp [msgOne, msgNone, ordHed, ordTel]
  | both p q => cases less <;> simp [msgOne, msgNone, ordHed, ordTel]
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

/-- `msgOne` with `%this` on a normal cell or `%both`: `%this` or a `%both` of normal halves, accepted against
a `%this` need. -/
theorem msgOne_this_pesW (d : NeedOrd) (hc : CelO d) (hd : SNormO d) (less : Cape) (r : Nat) :
    PesW (msgOne NeedOrd.this d less) (Need.this r) := by
  have key : ∀ p q : NeedOrd, ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) → SNormO p → SNormO q →
      ∀ lh lt, PesW (msgCap (NeedOrd.both (msgNone p lh) (msgNone q lt))) (Need.this r) := by
    intro p q hne hp hq lh lt
    rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with c | c
    · rw [c]; trivial
    · rw [c]
      simp only [PesW]
      exact ⟨fun e => hne ⟨msgNone_none p lh hp e.1, msgNone_none q lt hq e.2⟩,
        pesW_none _ (msgNone_norm p lh hp), pesW_none _ (msgNone_norm q lt hq)⟩
  cases d with
  | pair p q =>
    simp only [SNormO] at hd
    cases less with
    | cell lh lt => simp only [msgOne, ordHed, ordTel, Bool.true_or, decide_true, if_true]; exact key p q hd.1 hd.2.1 hd.2.2 lh lt
    | no => simp only [msgOne]; trivial
    | yes => simp only [msgOne]; trivial
  | both p q =>
    simp only [SNormO] at hd
    cases less with
    | cell lh lt => simp only [msgOne, ordHed, ordTel, Bool.true_or, decide_true, if_true]; exact key p q hd.1 hd.2.1 hd.2.2 lh lt
    | no => simp only [msgOne]; trivial
    | yes => simp only [msgOne]; trivial
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

/-! ## `+msg-need-ord` with `%none` or `%this` on one side -/

theorem msgOrd_none_r (n : NeedOrd) (hn : SNormO n) (less : Cape) : msgOrd n NeedOrd.none less = msgNone n less := by
  cases n with
  | none => simp [msgOrd, msgNone]
  | this => simp [msgOrd, msgNone]
  | lax a b => simp only [SNormO] at hn
  | pair p q => rw [← msgOne_none (NeedOrd.pair p q) trivial]; simp [msgOrd]
  | both p q => rw [← msgOne_none (NeedOrd.both p q) trivial]; simp [msgOrd]

theorem msgOrd_none_l (o : NeedOrd) (ho : SNormO o) (less : Cape) : msgOrd NeedOrd.none o less = msgNone o less := by
  cases o with
  | none => simp [msgOrd, msgNone]
  | this => simp [msgOrd, msgNone]
  | lax a b => simp only [SNormO] at ho
  | pair p q => rw [← msgOne_none (NeedOrd.pair p q) trivial]; simp [msgOrd]
  | both p q => rw [← msgOne_none (NeedOrd.both p q) trivial]; simp [msgOrd]

theorem msgOrd_this_l (o : NeedOrd) (hc : CelO o) (less : Cape) :
    msgOrd NeedOrd.this o less = msgOne NeedOrd.this o less := by
  cases o with
  | pair p q => simp [msgOrd]
  | both p q => simp [msgOrd]
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

/-! ## `+msg-need-ord-kept` -/

/-- **(PES-W) of what `+msg-need-ord-kept` returns**: on the shape of a normal need and a normal previous
shape. -/
theorem msgOrdKept_pesW : ∀ (ned : Need) (old : NeedOrd) (less : Cape) (np : NeedOrd), SNormN ned → SNormO old →
    msgOrdKept (needToOrd ned) old less = some np → PesW np ned := by
  intro ned
  induction ned with
  | lax gg r h t _ _ => intro old less np hn; simp only [SNormN] at hn
  | none =>
    intro old less np hn ho hk
    by_cases e : needToOrd Need.none = old
    · rw [msgOrdKept.eq_def, if_pos e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | lax a b => simp only [SNormO] at ho
      | none => exact absurd rfl e
      | this => simp only [needToOrd] at hk; cases hk; trivial
      | pair p q =>
        simp only [needToOrd] at hk
        cases hk
        rw [msgOrd_none_l _ ho]
        exact pesW_none _ (msgNone_norm _ less ho)
      | both p q =>
        simp only [needToOrd] at hk
        cases hk
        rw [msgOrd_none_l _ ho]
        exact pesW_none _ (msgNone_norm _ less ho)
  | this r =>
    intro old less np hn ho hk
    by_cases e : needToOrd (Need.this r) = old
    · rw [msgOrdKept.eq_def, if_pos e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | lax a b => simp only [SNormO] at ho
      | this => exact absurd rfl e
      | none => simp only [needToOrd] at hk; cases hk; rw [msgOrd_none_r NeedOrd.this trivial]; trivial
      | pair p q =>
        simp only [needToOrd] at hk
        cases hk
        rw [msgOrd_this_l _ (by trivial)]
        exact msgOne_this_pesW _ (by trivial) ho less r
      | both p q =>
        simp only [needToOrd] at hk
        cases hk
        rw [msgOrd_this_l _ (by trivial)]
        exact msgOne_this_pesW _ (by trivial) ho less r
  | pair h t ihh iht =>
    intro old less np hn ho hk
    have hn' := hn
    simp only [SNormN] at hn'
    by_cases e : needToOrd (Need.pair h t) = old
    · rw [msgOrdKept.eq_def, if_pos e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | lax a b => simp only [SNormO] at ho
      | this => simp only [needToOrd] at hk; cases hk; trivial
      | none =>
        simp only [needToOrd] at hk
        cases hk
        have e2 := msgOrd_none_r _ (snormO_of _ hn) less
        simp only [needToOrd] at e2
        rw [e2]
        exact msgNone_pesW _ less hn
      | pair p q =>
        simp only [SNormO] at ho
        simp only [needToOrd] at hk
        cases ha : msgOrdKept (needToOrd h) p (capeHed less) with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q (capeTel less) with
          | none => rw [ha, hb] at hk; cases hk
          | some b =>
            rw [ha, hb] at hk
            cases hk
            have wa := ihh p _ a hn'.2.1 ho.2.1 ha
            have wb := iht q _ b hn'.2.2 ho.2.2 hb
            have hne : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none) := fun c => by
              obtain ⟨c1, c2⟩ := c
              subst c1; subst c2
              exact hn'.1 ⟨wa, wb⟩
            show PesW (consOrd a b) (Need.pair h t)
            rw [consOrd_pair hne]
            simp only [PesW]
            exact ⟨hne, wa, wb⟩
      | both p q =>
        simp only [SNormO] at ho
        simp only [needToOrd] at hk
        cases ha : msgOrdKept (needToOrd h) p (capeHed less) with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q (capeTel less) with
          | none => rw [ha, hb] at hk; cases hk
          | some b =>
            rw [ha, hb] at hk
            cases hk
            have wa := ihh p _ a hn'.2.1 ho.2.1 ha
            have wb := iht q _ b hn'.2.2 ho.2.2 hb
            show PesW (NeedOrd.both a b) _
            simp only [PesW]
            refine ⟨fun c => ?_, wa, wb⟩
            obtain ⟨c1, c2⟩ := c
            subst c1; subst c2
            exact hn'.1 ⟨wa, wb⟩
  | both r h t ihh iht =>
    intro old less np hn ho hk
    have hn' := hn
    simp only [SNormN] at hn'
    by_cases e : needToOrd (Need.both r h t) = old
    · rw [msgOrdKept.eq_def, if_pos e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | lax a b => simp only [SNormO] at ho
      | this => simp only [needToOrd] at hk; cases hk; trivial
      | none =>
        simp only [needToOrd] at hk
        cases hk
        have e2 := msgOrd_none_r _ (snormO_of _ hn) less
        simp only [needToOrd] at e2
        rw [e2]
        exact msgNone_pesW _ less hn
      | pair p q =>
        simp only [SNormO] at ho
        simp only [needToOrd] at hk
        cases ha : msgOrdKept (needToOrd h) p (capeHed less) with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q (capeTel less) with
          | none => rw [ha, hb] at hk; cases hk
          | some b =>
            rw [ha, hb] at hk
            cases hk
            have wa := ihh p _ a hn'.2.1 ho.2.1 ha
            have wb := iht q _ b hn'.2.2 ho.2.2 hb
            show PesW (NeedOrd.both a b) _
            simp only [PesW]
            refine ⟨fun c => ?_, wa, wb⟩
            obtain ⟨c1, c2⟩ := c
            subst c1; subst c2
            exact hn'.1 ⟨wa, wb⟩
      | both p q =>
        simp only [SNormO] at ho
        simp only [needToOrd] at hk
        cases ha : msgOrdKept (needToOrd h) p (capeHed less) with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q (capeTel less) with
          | none => rw [ha, hb] at hk; cases hk
          | some b =>
            rw [ha, hb] at hk
            cases hk
            have wa := ihh p _ a hn'.2.1 ho.2.1 ha
            have wb := iht q _ b hn'.2.2 ho.2.2 hb
            show PesW (NeedOrd.both a b) _
            simp only [PesW]
            refine ⟨fun c => ?_, wa, wb⟩
            obtain ⟨c1, c2⟩ := c
            subst c1; subst c2
            exact hn'.1 ⟨wa, wb⟩

/-! ## `+bake-need` -/

theorem bake_shape {t : Option Bool} {all : Option (List (Nat × Noun))} {els : Option (Need × List (Nat × Noun))}
    {out : Need × List (Nat × Noun)}
    (h : (t.bind fun fit => if fit then all.map (fun i => (Need.none, i)) else els) = some out) :
    out.1 = Need.none ∨ els = some out := by
  cases t with
  | none => cases h
  | some fit =>
    cases fit with
    | true =>
      cases all with
      | none => cases h
      | some i => cases h; exact Or.inl rfl
    | false => exact Or.inr h

theorem consNeed_norm {a b : Need} (ha : SNormN a) (hb : SNormN b) : SNormN (consNeed a b) := by
  unfold consNeed
  split
  · trivial
  · rename_i c
    simp only [SNormN]
    exact ⟨c, ha, hb⟩

/-- **The need that `+bake-need` returns is normal.** -/
theorem bakeGo_norm : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (out : Need × List (Nat × Noun)),
    bakeGo ned k imm = some out → SNormN out.1 := by
  intro ned
  induction ned with
  | none =>
    intro k imm out h
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e]; trivial
    · cases e; trivial
  | this r =>
    intro k imm out h
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e]; trivial
    · cases e; trivial
  | lax gg r hh t _ _ =>
    intro k imm out h
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e]; trivial
    · cases e
  | pair p q ihp ihq =>
    intro k imm out h
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e]; trivial
    · cases hl : bakeGo p (So.hed k) imm with
      | none => rw [hl] at e; cases e
      | some l =>
        rw [hl] at e
        simp only [Option.bind_some] at e
        cases hr : bakeGo q (So.tel k) l.2 with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          cases e
          exact consNeed_norm (ihp _ _ _ hl) (ihq _ _ _ hr)
  | both r0 hh t ihh iht =>
    intro k imm out h
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e]; trivial
    · cases hl : bakeGo hh (So.hed k) imm with
      | none => rw [hl] at e; cases e
      | some l =>
        rw [hl] at e
        simp only [Option.bind_some] at e
        cases hr : bakeGo t (So.tel k) l.2 with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          cases e
          have na := ihh _ _ _ hl
          have nb := iht _ _ _ hr
          show SNormN (match consNeed l.1 r.1 with
            | Need.pair x y => (Need.both r0 x y, r.2)
            | _ => (Need.this r0, r.2)).1
          by_cases c : l.1 = Need.none ∧ r.1 = Need.none
          · have e2 : consNeed l.1 r.1 = Need.none := by unfold consNeed; rw [if_pos c]
            rw [e2]; trivial
          · have e2 : consNeed l.1 r.1 = Need.pair l.1 r.1 := by unfold consNeed; rw [if_neg c]
            rw [e2]
            show SNormN (Need.both r0 l.1 r.1)
            simp only [SNormN]
            exact ⟨c, na, nb⟩

theorem bakeNeed_norm {ned : Need} {k : Sock} {out : Need × List (Nat × Noun)} (h : bakeNeed ned k = some out) :
    SNormN out.1 := bakeGo_norm ned k [] out h

end Formalization.SkaModel.Total
