import proofs.Total.HeldOut
import proofs.Total.ColLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # What is met from the shape that `+held-out` returns

`+held-out` (`heldOut`, `proofs/Model/Ska/ShapeCollapse.lean`) takes the whole register away from a noun that
every call site makes anew: a `%both` under a cell of `fre` becomes the cell of its halves, each made full by
`+full-ord`.  The laws of the collapse are about the shape `s` in front of `+held-out` (master's order `LeO`,
`shapeCol_cover`); the entry code is compiled against `heldOut s fre`.  Two laws carry the clauses of
`cover_of` (`ColLook.lean`) over:

* `leH_heldOut`: what is under `s` in master's order is met from `heldOut s fre` with conses (`LeH`): where the
  two shapes differ, `heldOut s fre` is a cell that can be consed (`fullOrd_full`), and everything is met from
  such a cell (`leH_of_full`).
* `inO_heldOut`: a look that `s` answers is answered by `heldOut s fre`: a cell that can be consed has cells or
  a whole noun at every axis.

Both hold for every cape `fre`: no law reads it as a fact about the call sites. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- A shape that can be consed answers every look. -/
theorem inO_of_full : ∀ (s : NeedOrd) (a : Nat), FullO s = true → InO s a
  | NeedOrd.this, _, _ => by simp [InO]
  | NeedOrd.both _ _, _, _ => by simp [InO]
  | NeedOrd.none, _, h => by simp [FullO] at h
  | NeedOrd.lax _ _, _, h => by simp [FullO] at h
  | NeedOrd.pair p q, a, h => by
    have hpq := fullO_pair.1 h
    simp only [InO]
    refine Or.inr ?_
    by_cases c : cap a = 2
    · rw [ite_eq_left c]; exact inO_of_full p _ hpq.1
    · rw [ite_eq_right c]; exact inO_of_full q _ hpq.2

/-- **What is under the shape in master's order is met, with conses, from what `+held-out` returns of it.** -/
theorem leH_heldOut : ∀ (s : NeedOrd) (f : Cape) (m t : NeedOrd), heldOut s f = some m → LeO t s → LeH t m := by
  intro s
  induction s with
  | none =>
    intro f m t h hl
    cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact leH_of_leO _ _ hl)
  | this =>
    intro f m t h hl
    cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact leH_this _)
  | lax a b _ _ =>
    intro f m t h hl
    cases f with
    | cell fh ft => simp [heldOut] at h
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact leH_of_leO _ _ hl
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact leH_of_leO _ _ hl
  | pair p q ihp ihq =>
    intro f m t h hl
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      cases t with
      | none => exact leH_none _
      | this => simp [LeO] at hl
      | both _ _ => simp [LeO] at hl
      | pair tp tq =>
        simp only [LeO] at hl
        exact ⟨ihp _ _ _ ha hl.1, ihq _ _ _ hb hl.2⟩
      | lax tp tq =>
        simp only [LeO] at hl
        exact ⟨ihp _ _ _ ha hl.1, ihq _ _ _ hb hl.2⟩
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact leH_of_leO _ _ hl
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact leH_of_leO _ _ hl
  | both p q ihp ihq =>
    intro f m t h hl
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
      exact leH_of_full _ _ (fullO_pair.2 ⟨fullOrd_full _ _ _ ha', fullOrd_full _ _ _ hb'⟩)
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact leH_both _ _ _
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact leH_both _ _ _

/-- **A look that the shape answers is answered by what `+held-out` returns of it.** -/
theorem inO_heldOut : ∀ (s : NeedOrd) (f : Cape) (m : NeedOrd) (x : Nat), heldOut s f = some m → InO s x →
    InO m x := by
  intro s
  induction s with
  | none =>
    intro f m x h hi
    cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact hi)
  | this =>
    intro f m x h hi
    cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact hi)
  | lax a b _ _ =>
    intro f m x h hi
    cases f with
    | cell fh ft => simp [heldOut] at h
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hi
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hi
  | pair p q ihp ihq =>
    intro f m x h hi
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [InO] at hi ⊢
      refine hi.imp id fun h2 => ?_
      by_cases c : cap x = 2
      · rw [ite_eq_left c] at h2 ⊢; exact ihp _ _ _ ha h2
      · rw [ite_eq_right c] at h2 ⊢; exact ihq _ _ _ hb h2
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hi
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hi
  | both p q ihp ihq =>
    intro f m x h hi
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
      exact inO_of_full _ _ (fullO_pair.2 ⟨fullOrd_full _ _ _ ha', fullOrd_full _ _ _ hb'⟩)
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hi
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hi

end Formalization.SkaModel.Total
