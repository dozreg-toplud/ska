import proofs.Model.Ska.Types

/-! # A shape that has a noun in parts alone, under a target that wants the noun whole

`+held-out` turns a noun that the code wants whole and in parts (`%both`) into all of its parts, with no
register for the whole, where every call site makes the cell anew (`+full-ord`).  The block that wants the noun
whole conses it (`+whole-pre`, `+whole-need` in `+coerce-sure`, and `+whole-need` in `+coerce-soft`).  A cons
needs every part: `+whole-need` crashes at a part with nothing (`%whole-need-none`).

This file has the two definitions on shapes that say when that crash is not met.  They are shared by the track
of the choice of a shape (what `+held-out` returns) and the track of the entry code (what `+whole-need` asks).

* `FullO s`: the noun of the shape `s` can be consed from its registers: a `%this` and a `%both` have it in a
  register, a cell has it when both halves can be consed.  A `%none` and a `%lax` cannot.
* `LeH t s`: the target `t` is met from the shape `s`, where a cell of `s` that is `FullO` counts as its noun
  whole.  It is `LeO` (`proofs/Total/LaxOrd.lean`: under a `%this` or a `%both` anything; under a pair a pair or
  a `%lax`, part by part; under a `%lax` a `%lax`, part by part; under `%none` nothing) with one more case: a
  `%this` or a `%both` under a cell that is `FullO`.

For example the code of one branch reads `+6` and `+7` of the subject and the other branch compares `+3` with a
constant.  Master's shape at `+3` is `%both` of two `%this`.  Where every call site conses `+3` anew, `+held-out`
gives the cell of two `%this`, which is `FullO`, and the block of the second branch conses `+3` from the two
registers.
-/

namespace Formalization.SkaModel.Total

open Formalization.SkaModel

/-- **The noun of the shape can be consed from its registers**: `+whole-need` of a need of this shape meets no
`%whole-need-none` and no `%lax-in-a-shape`. -/
def FullO : NeedOrd → Bool
  | NeedOrd.this => true
  | NeedOrd.both _ _ => true
  | NeedOrd.pair p q => FullO p && FullO q
  | NeedOrd.none => false
  | NeedOrd.lax _ _ => false

/-- **The target `t` is met from the shape `s`, a cell of `s` that can be consed counting as its noun whole.** -/
def LeH : NeedOrd → NeedOrd → Prop
  | NeedOrd.none, _ => True
  | _, NeedOrd.this => True
  | _, NeedOrd.both _ _ => True
  | NeedOrd.pair tp tq, NeedOrd.pair sp sq => LeH tp sp ∧ LeH tq sq
  | NeedOrd.lax tp tq, NeedOrd.pair sp sq => LeH tp sp ∧ LeH tq sq
  | NeedOrd.lax tp tq, NeedOrd.lax sp sq => LeH tp sp ∧ LeH tq sq
  | NeedOrd.this, NeedOrd.pair sp sq => FullO (NeedOrd.pair sp sq) = true
  | NeedOrd.both _ _, NeedOrd.pair sp sq => FullO (NeedOrd.pair sp sq) = true
  | _, _ => False

@[simp] theorem leH_none (s : NeedOrd) : LeH NeedOrd.none s := by cases s <;> simp [LeH]
@[simp] theorem leH_this (t : NeedOrd) : LeH t NeedOrd.this := by cases t <;> simp [LeH]
@[simp] theorem leH_both (t h u : NeedOrd) : LeH t (NeedOrd.both h u) := by cases t <;> simp [LeH]

theorem leH_of_none {t : NeedOrd} (h : LeH t NeedOrd.none) : t = NeedOrd.none := by
  cases t <;> simp [LeH] at h ⊢

theorem fullO_pair {p q : NeedOrd} : FullO (NeedOrd.pair p q) = true ↔ FullO p = true ∧ FullO q = true := by
  simp [FullO]

/-- **Every target is met from a shape whose noun can be consed.** -/
theorem leH_of_full : ∀ (s t : NeedOrd), FullO s = true → LeH t s
  | NeedOrd.this, t, _ => leH_this t
  | NeedOrd.both h u, t, _ => leH_both t h u
  | NeedOrd.none, _, h => by simp [FullO] at h
  | NeedOrd.lax _ _, _, h => by simp [FullO] at h
  | NeedOrd.pair p q, t, h => by
    have hpq := fullO_pair.1 h
    cases t with
    | none => exact leH_none _
    | this => exact h
    | both _ _ => exact h
    | pair tp tq => exact ⟨leH_of_full p tp hpq.1, leH_of_full q tq hpq.2⟩
    | lax tp tq => exact ⟨leH_of_full p tp hpq.1, leH_of_full q tq hpq.2⟩

/-- A target that wants the noun whole, met from a cell: the cell can be consed. -/
theorem LeH.full_of_this {p q : NeedOrd} (h : LeH NeedOrd.this (NeedOrd.pair p q)) :
    FullO (NeedOrd.pair p q) = true := h

theorem LeH.full_of_both {a b p q : NeedOrd} (h : LeH (NeedOrd.both a b) (NeedOrd.pair p q)) :
    FullO (NeedOrd.pair p q) = true := h

end Formalization.SkaModel.Total
