import lemmas.RunS.RunSoftEmitCons
import lemmas.RunS.RunBornMean

/-!
# `kno` of `+soft-emit`: the head of the trap rebuilt on the cold path of a deferred `%mean`

Track RN1, run forty-one, 2026-12-23, the seventh Hoon round.  On the cold path of a deferred `%mean` (kind 2)
`+soft-emit` hands `+soft-cons` the sock `kno` (Hoon 5544 to 5546, `softKno` of
`lemmas/Run/Model/Ska/SccLoopSoftTry.lean`): the callee's sock with axis 2 known as the arm's formula `fol.b.s`.
Before the round it handed `less.b.s`, and where the callee's need has nothing at axis 2 and the bell does not know
axis 2 the rebuilt trap had `0` at its head (track FIN, run eighteen: `fin/r18/hd/repro.hoon`).

* `softKno_mean`: at kind 2, with a sock that is not `%void`, `kno` is `[[& r] [fol d]]`.
* `softKno_hed`: its head is `[& fol]`.
* `subjectOf_kno_head`, `subjectOfW_kno_head` (**the gain**): where the need has nothing at axis 2 (the need is
  `%none`, or a `%pair` whose head is `%none`) and neither the root nor axis 2 is a noun handed on, the subject that
  `+soft-cons` builds is a cell whose head is the arm's formula.  `subjectOf` is the subject of the semantics
  (`softJump`), `subjectOfW` the one of the law of `+soft-cons` (`soft_cons`: the noun in `rub`).

In the other cases (a `%this` or a `%both` at the root or at axis 2, a noun handed on there) the head is the
caller's noun, as before the round: nothing here says what it is.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **`kno` at a deferred `%mean`** is `[[& r] [fol d]]`: axis 2 is known, and it is the arm's formula. -/
theorem softKno_mean {e : SoftCall} (hk : e.kin = 2) (hb : e.b.less ≠ Sock.void) :
    ∃ r d, softKno e = Sock.mk (Cape.cell Cape.yes r) (C e.b.fol d) := by
  rw [softKno_two hk]
  have ht := tel_ne_void hb
  cases hT : So.tel e.b.less with
  | void => exact absurd hT ht
  | mk r d2 =>
    refine ⟨r, d2, ?_⟩
    show (if Ca.con Cape.yes r = Cape.no then Sock.dunno else Sock.mk (Ca.con Cape.yes r) (C e.b.fol d2)) = _
    have hc : Ca.con Cape.yes r = Cape.cell Cape.yes r := by simp [Ca.con]
    rw [hc, if_neg (by simp)]

/-- The head of `kno` at a deferred `%mean` is `[& fol]`. -/
theorem softKno_hed {e : SoftCall} (hk : e.kin = 2) (hb : e.b.less ≠ Sock.void) :
    So.hed (softKno e) = Sock.mk Cape.yes e.b.fol := by
  obtain ⟨r, d, h⟩ := softKno_mean hk hb
  rw [h]; rfl

/-- **THE GAIN, the subject of the semantics**: on the cold path of a deferred `%mean`, where the callee's need has
nothing at axis 2 and neither the root nor axis 2 is a noun handed on, the trap that is pushed is a cell whose head
is the arm's formula. -/
theorem subjectOf_kno_head {e : SoftCall} (hk : e.kin = 2) (hb : e.b.less ≠ Sock.void)
    {tom : List (Nat × Noun)} {m : Regs} {S : Noun} (h1 : tom.lookup 1 = none) (h2 : tom.lookup 2 = none)
    (hn : e.ned = Need.none ∨ ∃ t, e.ned = Need.pair Need.none t)
    (hS : subjectOf tom m e.ned 1 (softKno e) = some S) : ∃ t', S = C e.b.fol t' := by
  obtain ⟨r, d, hK⟩ := softKno_mean hk hb
  rw [hK] at hS
  rcases hn with hn | ⟨t, hn⟩
  · rw [hn, subjectOf.eq_def] at hS
    simp only [h1] at hS
    exact ⟨d, (Option.some.inj hS).symm⟩
  · rw [hn, subjectOf.eq_def] at hS
    simp only [h1] at hS
    have hh : subjectOf tom m Need.none (Hoon.pegF 1 2) (So.hed (Sock.mk (Cape.cell Cape.yes r) (C e.b.fol d))) =
        some e.b.fol := by
      rw [subjectOf.eq_def]
      have e2 : Hoon.pegF 1 2 = 2 := by rw [Hoon.pegF]; simp
      have h2' : tom.lookup (Hoon.pegF 1 2) = none := by rw [e2]; exact h2
      simp only [h2']
      rfl
    rw [hh, Option.bind_some] at hS
    cases hT : subjectOf tom m t (Hoon.pegF 1 3) (So.tel (Sock.mk (Cape.cell Cape.yes r) (C e.b.fol d))) with
    | none => rw [hT] at hS; cases hS
    | some b => rw [hT] at hS; exact ⟨b, (Option.some.inj hS).symm⟩

/-- **THE GAIN, the noun in `rub`** (`soft_cons`: the ops of `+soft-cons` leave `subjectOfW` in `rub`): the same of
the subject with the walks. -/
theorem subjectOfW_kno_head {e : SoftCall} (hk : e.kin = 2) (hb : e.b.less ≠ Sock.void)
    {tomV : List (Nat × Noun)} {m : Regs} {S : Noun} (h1 : tomV.lookup 1 = none) (h2 : tomV.lookup 2 = none)
    (hn : e.ned = Need.none ∨ ∃ t, e.ned = Need.pair Need.none t)
    (hS : subjectOfW tomV m e.ned 1 (softKno e) = some S) : ∃ t', S = C e.b.fol t' := by
  obtain ⟨r, d, hK⟩ := softKno_mean hk hb
  rw [hK] at hS
  rcases hn with hn | ⟨t, hn⟩
  · rw [hn, subjectOfW.eq_def] at hS
    simp only [h1] at hS
    exact ⟨d, (Option.some.inj hS).symm⟩
  · rw [hn, subjectOfW.eq_def] at hS
    simp only [h1] at hS
    have hh : subjectOfW tomV m Need.none (Hoon.pegF 1 2) (So.hed (Sock.mk (Cape.cell Cape.yes r) (C e.b.fol d))) =
        some e.b.fol := by
      rw [subjectOfW.eq_def]
      have e2 : Hoon.pegF 1 2 = 2 := by rw [Hoon.pegF]; simp
      have h2' : tomV.lookup (Hoon.pegF 1 2) = none := by rw [e2]; exact h2
      simp only [h2']
      rfl
    rw [hh, Option.bind_some] at hS
    cases hT : subjectOfW tomV m t (Hoon.pegF 1 3) (So.tel (Sock.mk (Cape.cell Cape.yes r) (C e.b.fol d))) with
    | none => rw [hT] at hS; cases hS
    | some b => rw [hT] at hS; exact ⟨b, (Option.some.inj hS).symm⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.subjectOf_kno_head
#print axioms Formalization.SkaModel.RunSpec.subjectOfW_kno_head
