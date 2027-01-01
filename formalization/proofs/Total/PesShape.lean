import proofs.Total.FinPes
import proofs.Total.ShapeNorm
import proofs.Total.HeldOut

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PES-W) of what `+msg-need-ord-kept` returns

`msgOrdKept_pesW`: the shape `np` that `+msg-need-ord-kept` makes of the shape of a need `ned` and a
previous shape meets (PES-W) against `ned`, the relation under which the walk of `+coerce-soft` returns
(`proofs/Total/FinPes.lean`), when the need and the previous shape are NORMAL: no `%lax`, no cell and no `%both`
of two `%none` (`SNormN`, `SNormO`).

* `bakeGo_norm`: the need that `+bake-need` returns is normal (its cells are made by `+cons-need`, and a `%both`
  stays one only over a cell);
* `pesW_norm`: a shape with (PES-W) against some need is normal, so the shapes that `+msg-need-ord-kept` returns
  are normal ones again.

The cases of `+msg-need-ord-kept` and why `+coerce-soft` accepts each: the previous shape takes the place whole
(`%this`: always accepted); one side is `%none` (the other side with its cells cut to `%this` where the sock is
not a cell or the split is over `split-max`, `msgNone`: a `%this` over a part of the need, or the need's own
cell); the new shape is `%this` over a cell of the previous one (`%both` or `%this`, never a bare cell, which the
walk would crash on); two cells or `%both`, part by part. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

/-! ## Normal shapes and needs -/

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
    | this r => exact ⟨h.1, pesW_norm p _ h.2.1.1, pesW_norm q _ h.2.1.2⟩
    | both r a b => exact ⟨h.1, pesW_norm p _ h.2.1.1, pesW_norm q _ h.2.1.2⟩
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

/-! ## `+full-ord`, `+held-out` -/

/-- `+held-out` of a shape that can be consed back can be consed back. -/
theorem heldOut_full : ∀ (s : NeedOrd) (f : Cape) (m : NeedOrd), heldOut s f = some m → FullO s = true →
    FullO m = true := by
  intro s
  induction s with
  | none => intro f m _ hf; simp [FullO] at hf
  | lax a b _ _ => intro f m _ hf; simp [FullO] at hf
  | this => intro f m h _; cases f <;> simp only [heldOut, Option.some.injEq] at h <;> subst h <;> rfl
  | pair p q ihp ihq =>
    intro f m h hf
    cases f with
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hf
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hf
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact fullO_pair.2 ⟨ihp _ _ ha (fullO_pair.1 hf).1, ihq _ _ hb (fullO_pair.1 hf).2⟩
  | both p q _ _ =>
    intro f m h _
    cases f with
    | yes => rw [heldOut_atom _ rfl] at h; cases h; rfl
    | no => rw [heldOut_atom _ rfl] at h; cases h; rfl
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, _, a', ha', b, _, b', hb', rfl⟩ := h
      exact fullO_pair.2 ⟨fullOrd_full _ _ _ ha', fullOrd_full _ _ _ hb'⟩

/-- **(PES-W) of what `+full-ord` returns**: the shape that `+full-ord` makes of an accepted shape is
accepted against the same need. -/
theorem pesW_fullOrd : ∀ (a : NeedOrd) (f : Cape) (r : NeedOrd) (x : Need), fullOrd a f = some r → PesW a x →
    PesW r x := by
  intro a
  induction a with
  | none => intro f r x h _; simp only [fullOrd, Option.some.injEq] at h; subst h; simp only [PesW]
  | this => intro f r x h _; simp only [fullOrd, Option.some.injEq] at h; subst h; simp only [PesW]
  | lax a b _ _ => intro f r x h; simp [fullOrd] at h
  | both p q _ _ => intro f r x h hw; simp only [fullOrd, Option.some.injEq] at h; subst h; exact hw
  | pair p q ihp ihq =>
    intro f r x h hw
    have atom : PesW (NeedOrd.both p q) x := by
      simp only [PesW] at hw ⊢
      cases x with
      | none => exact ⟨hw.1, hw.2⟩
      | pair u v => exact ⟨hw.1, hw.2⟩
      | this w => exact ⟨hw.1, hw.2.1⟩
      | both w u v => exact ⟨hw.1, hw.2.1⟩
      | lax gg w u v => exact hw.2.elim
    cases f with
    | yes => simp only [fullOrd, Option.some.injEq] at h; subst h; exact atom
    | no => simp only [fullOrd, Option.some.injEq] at h; subst h; exact atom
    | cell fh ft =>
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      have hfu : FullO (NeedOrd.pair a b) = true := fullO_pair.2 ⟨fullOrd_full _ _ _ ha, fullOrd_full _ _ _ hb⟩
      simp only [PesW] at hw ⊢
      refine ⟨fun c => fullOrd_ne_none ha c.1, ?_⟩
      cases x with
      | none => exact ⟨ihp _ _ _ ha hw.2.1, ihq _ _ _ hb hw.2.2⟩
      | pair u v => exact ⟨ihp _ _ _ ha hw.2.1, ihq _ _ _ hb hw.2.2⟩
      | this w => exact ⟨⟨ihp _ _ _ ha hw.2.1.1, ihq _ _ _ hb hw.2.1.2⟩, hfu⟩
      | both w u v => exact ⟨⟨ihp _ _ _ ha hw.2.1.1, ihq _ _ _ hb hw.2.1.2⟩, hfu⟩
      | lax gg w u v => exact hw.2.elim

/-- **(PES-W) of what `+held-out` returns**: where the function is called with a cell of parts alone, a noun
that the shape wanted whole and in parts comes in all of its parts, and a whole register of the code is met by
the conses of `+coerce-soft`. -/
theorem pesW_heldOut : ∀ (k : NeedOrd) (f : Cape) (m : NeedOrd) (ned : Need), heldOut k f = some m →
    PesW k ned → PesW m ned := by
  intro k
  induction k with
  | none => intro f m ned h hw; cases f <;> simp only [heldOut, Option.some.injEq] at h <;> subst h <;> exact hw
  | this => intro f m ned h hw; cases f <;> simp only [heldOut, Option.some.injEq] at h <;> subst h <;> exact hw
  | lax a b _ _ => intro f m ned h hw; simp only [PesW] at hw
  | pair p q ihp ihq =>
    intro f m ned h hw
    cases f with
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hw
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hw
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [PesW] at hw ⊢
      refine ⟨fun c => hw.1 ⟨heldOut_none (c.1 ▸ ha), heldOut_none (c.2 ▸ hb)⟩, ?_⟩
      cases ned with
      | none => exact ⟨ihp _ _ _ ha hw.2.1, ihq _ _ _ hb hw.2.2⟩
      | pair u v => exact ⟨ihp _ _ _ ha hw.2.1, ihq _ _ _ hb hw.2.2⟩
      | this w =>
        exact ⟨⟨ihp _ _ _ ha hw.2.1.1, ihq _ _ _ hb hw.2.1.2⟩,
          fullO_pair.2 ⟨heldOut_full _ _ _ ha (fullO_pair.1 hw.2.2).1, heldOut_full _ _ _ hb (fullO_pair.1 hw.2.2).2⟩⟩
      | both w u v =>
        exact ⟨⟨ihp _ _ _ ha hw.2.1.1, ihq _ _ _ hb hw.2.1.2⟩,
          fullO_pair.2 ⟨heldOut_full _ _ _ ha (fullO_pair.1 hw.2.2).1, heldOut_full _ _ _ hb (fullO_pair.1 hw.2.2).2⟩⟩
      | lax gg w u v => exact hw.2.elim
  | both p q ihp ihq =>
    intro f m ned h hw
    cases f with
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hw
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hw
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
      have hfu : FullO (NeedOrd.pair a' b') = true :=
        fullO_pair.2 ⟨fullOrd_full _ _ _ ha', fullOrd_full _ _ _ hb'⟩
      simp only [PesW] at hw ⊢
      refine ⟨fun c => fullOrd_ne_none ha' c.1, ?_⟩
      cases ned with
      | none => exact ⟨pesW_fullOrd _ _ _ _ ha' (ihp _ _ _ ha hw.2.1), pesW_fullOrd _ _ _ _ hb' (ihq _ _ _ hb hw.2.2)⟩
      | pair u v =>
        exact ⟨pesW_fullOrd _ _ _ _ ha' (ihp _ _ _ ha hw.2.1), pesW_fullOrd _ _ _ _ hb' (ihq _ _ _ hb hw.2.2)⟩
      | this w =>
        exact ⟨⟨pesW_fullOrd _ _ _ _ ha' (ihp _ _ _ ha hw.2.1), pesW_fullOrd _ _ _ _ hb' (ihq _ _ _ hb hw.2.2)⟩,
          hfu⟩
      | both w u v =>
        exact ⟨⟨pesW_fullOrd _ _ _ _ ha' (ihp _ _ _ ha hw.2.1), pesW_fullOrd _ _ _ _ hb' (ihq _ _ _ hb hw.2.2)⟩,
          hfu⟩
      | lax gg w u v => exact hw.2.elim

/-! ## `msgNone`, `msgOne` -/

/-- `msgNone` of the shape of a normal need is accepted against the need: a `%this` over a part, or the need's
own cell. -/
theorem msgNone_pesW : ∀ (ned : Need) (less : Lore), SNormN ned → PesW (msgNone (needToOrd ned) less) ned
  | Need.none, _, _ => rfl
  | Need.this _, _, _ => trivial
  | Need.lax _ _ _ _, _, hn => by simp only [SNormN] at hn
  | Need.pair h t, less, hn => by
    have hn' := hn
    simp only [SNormN] at hn'
    simp only [needToOrd]
    cases hf : less.flat with
    | false =>
      rw [msgNone_pair_split _ _ hf]
      rcases msgCapL_cases less (consOrd (msgNone (needToOrd h) less.hed) (msgNone (needToOrd t) less.tel)) with c | c
      · rw [c]; trivial
      · rw [c]
        have hne : ¬ (msgNone (needToOrd h) less.hed = NeedOrd.none ∧
            msgNone (needToOrd t) less.tel = NeedOrd.none) :=
          fun e => hn'.1 ⟨needToOrd_none (msgNone_none _ less.hed (snormO_of h hn'.2.1) e.1),
            needToOrd_none (msgNone_none _ less.tel (snormO_of t hn'.2.2) e.2)⟩
        rw [consOrd_pair hne]
        simp only [PesW]
        exact ⟨hne, msgNone_pesW h less.hed hn'.2.1, msgNone_pesW t less.tel hn'.2.2⟩
    | true => rw [msgNone_pair_flat _ _ hf]; trivial
  | Need.both r h t, less, hn => by
    have hn' := hn
    simp only [SNormN] at hn'
    simp only [needToOrd]
    cases hf : less.flat with
    | false =>
      rw [msgNone_both_split _ _ hf]
      rcases msgCapL_cases less (NeedOrd.both (msgNone (needToOrd h) less.hed) (msgNone (needToOrd t) less.tel))
        with c | c
      · rw [c]; trivial
      · rw [c]
        simp only [PesW]
        exact ⟨fun e => hn'.1 ⟨needToOrd_none (msgNone_none _ less.hed (snormO_of h hn'.2.1) e.1),
            needToOrd_none (msgNone_none _ less.tel (snormO_of t hn'.2.2) e.2)⟩,
          msgNone_pesW h less.hed hn'.2.1, msgNone_pesW t less.tel hn'.2.2⟩
    | true => rw [msgNone_both_flat _ _ hf]; trivial

/-- `msgOne` with `%this` on a normal cell or `%both`: `%this` or a `%both` of normal halves, accepted against
a `%this` need. -/
theorem msgOne_this_pesW (d : NeedOrd) (hc : CelO d) (hd : SNormO d) (less : Lore) (r : Nat) :
    PesW (msgOne NeedOrd.this d less) (Need.this r) := by
  have key : ∀ p q : NeedOrd, ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) → SNormO p → SNormO q →
      PesW (msgCapL less (NeedOrd.both (msgNone p less.hed) (msgNone q less.tel))) (Need.this r) := by
    intro p q hne hp hq
    rcases msgCapL_cases less (NeedOrd.both (msgNone p less.hed) (msgNone q less.tel)) with c | c
    · rw [c]; trivial
    · rw [c]
      simp only [PesW]
      exact ⟨fun e => hne ⟨msgNone_none p less.hed hp e.1, msgNone_none q less.tel hq e.2⟩,
        pesW_none _ (msgNone_norm p less.hed hp), pesW_none _ (msgNone_norm q less.tel hq)⟩
  cases d with
  | pair p q =>
    simp only [SNormO] at hd
    rcases msgOne_this_cases (NeedOrd.pair p q) less with e | e
    · rw [e]; trivial
    · rw [e]; exact key p q hd.1 hd.2.1 hd.2.2
  | both p q =>
    simp only [SNormO] at hd
    rcases msgOne_this_cases (NeedOrd.both p q) less with e | e
    · rw [e]; trivial
    · rw [e]; exact key p q hd.1 hd.2.1 hd.2.2
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

/-! ## `+msg-need-ord-kept` -/

/-- **(PES-W) of what `+msg-need-ord-kept` returns**: on the shape of a normal need and a normal previous
shape. -/
theorem msgOrdKept_pesW : ∀ (ned : Need) (old : NeedOrd) (less : Lore) (np : NeedOrd), SNormN ned → SNormO old →
    msgOrdKept (needToOrd ned) old less = some np → PesW np ned := by
  intro ned
  induction ned with
  | lax gg r h t _ _ => intro old less np hn; simp only [SNormN] at hn
  | none =>
    intro old less np hn ho hk
    by_cases e : needToOrd Need.none = old
    · rw [msgOrdKept.eq_def, ite_eq_left e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, ite_eq_right e] at hk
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
    · rw [msgOrdKept.eq_def, ite_eq_left e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, ite_eq_right e] at hk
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
    · rw [msgOrdKept.eq_def, ite_eq_left e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, ite_eq_right e] at hk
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
        cases ha : msgOrdKept (needToOrd h) p less.hed with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q less.tel with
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
        cases ha : msgOrdKept (needToOrd h) p less.hed with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q less.tel with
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
    · rw [msgOrdKept.eq_def, ite_eq_left e] at hk; cases hk; exact pesW_self _ hn
    · rw [msgOrdKept.eq_def, ite_eq_right e] at hk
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
        cases ha : msgOrdKept (needToOrd h) p less.hed with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q less.tel with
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
        cases ha : msgOrdKept (needToOrd h) p less.hed with
        | none => rw [ha] at hk; cases hk
        | some a =>
          cases hb : msgOrdKept (needToOrd t) q less.tel with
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
          · have e2 : consNeed l.1 r.1 = Need.none := by unfold consNeed; rw [ite_eq_left c]
            rw [e2]; trivial
          · have e2 : consNeed l.1 r.1 = Need.pair l.1 r.1 := by unfold consNeed; rw [ite_eq_right c]
            rw [e2]
            show SNormN (Need.both r0 l.1 r.1)
            simp only [SNormN]
            exact ⟨c, na, nb⟩

theorem bakeNeed_norm {ned : Need} {k : Sock} {out : Need × List (Nat × Noun)} (h : bakeNeed ned k = some out) :
    SNormN out.1 := bakeGo_norm ned k [] out h

end Formalization.SkaModel.Total
