import lemmas.Run.Model.Ska.SccLoopSoft2
import lemmas.Run.Model.Checks.Ska.RawStGenCheck

/-! # The mark of a call by subject (track NS, 2026-12-23)

`BySub s`: some block of the state `s` of `+run` ends in `%jsp` / `%jsf`, or holds an op `%csl` / `%csf`, or an
op `%csm` whose memo key is an ATOM.  These are the forms that only `mono` `&` writes (the pessimistic blocks of
`monoBlocksR` / `monoBlocks`: `jumpOpR` / `callOpR` with `pes = some _`).  A `%csm` with a CELL key is NOT in the
mark: the soft walk writes it too (a persistently memoized call: `keyBlockS`, `callOp` with `pes = none` on a
cell key; Hoon lines 4001 and 4034, "persistent memoization: always %csm").

This file holds the definition and its carried form only: `opOK` / `finOK` / `blobOK` are the Boolean tests of
an op, a terminator and a block, `NoSubB` says every block of a block map passes, and `not_bySub_iff` ties the
two.  The theorem that the soft walk `runLCS2` keeps `¬ BySub` is `walkNoSub` (`lemmas/Run/NoSubWalk.lean`). -/

namespace Formalization.SkaModel.NS

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- An op that is no call by subject: not `%csl`, not `%csf`, and not a `%csm` whose key is an atom. -/
def opOK : Pole → Bool
  | Pole.csl _ _ _ => false
  | Pole.csf _ _ _ _ => false
  | Pole.csm _ _ _ (Noun.atom _) => false
  | _ => true

/-- A terminator that is no jump by subject: not `%jsp`, not `%jsf`. -/
def finOK : Termin → Bool
  | Termin.jsp _ _ => false
  | Termin.jsf _ _ _ => false
  | _ => true

/-- A block with no call by subject. -/
def blobOK (b : Blob) : Bool := finOK b.fin && b.body.all opOK

/-- Every block of the map passes `blobOK`. -/
def NoSubB {Map : Type → Type} [HoonMap Map] (blocks : Map Blob) : Prop :=
  ∀ o b, HoonMap.get blocks o = some b → blobOK b = true

theorem finOK_eq_false {t : Termin} :
    finOK t = false ↔ (∃ a r, t = Termin.jsp a r) ∨ (∃ a r n, t = Termin.jsf a r n) := by
  cases t <;> simp [finOK]

theorem opOK_eq_false {p : Pole} :
    opOK p = false ↔ (∃ a x d, p = Pole.csl a x d) ∨ (∃ a x d n, p = Pole.csf a x d n) ∨
      (∃ a x d k, p = Pole.csm a x d (Noun.atom k)) := by
  cases p with
  | csm a s d k => cases k <;> simp [opOK]
  | _ => simp [opOK]

end Formalization.SkaModel.NS

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **The mark of a call by subject** in the state of `+run` (the text is the coordinator's, 2026-12-23). -/
def BySub (s : GenSf TM) : Prop := ∃ o b, HoonMap.get s.g.blocks o = some b ∧
  ((∃ a r, b.fin = Termin.jsp a r) ∨ (∃ a r n, b.fin = Termin.jsf a r n) ∨
   ∃ p ∈ b.body, (∃ a x d, p = Pole.csl a x d) ∨ (∃ a x d n, p = Pole.csf a x d n) ∨
                 (∃ a x d k, p = Pole.csm a x d (Noun.atom k)))

/-- `¬ BySub` is the carried form: every block passes `blobOK`. -/
theorem not_bySub_iff (s : GenSf TM) : ¬ BySub s ↔ NS.NoSubB s.g.blocks := by
  constructor
  · intro h o b hb
    unfold NS.blobOK
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun p hp => ?_⟩
    · cases hf : NS.finOK b.fin with
      | true => rfl
      | false =>
        rcases NS.finOK_eq_false.1 hf with h1 | h1
        · exact absurd ⟨o, b, hb, Or.inl h1⟩ h
        · exact absurd ⟨o, b, hb, Or.inr (Or.inl h1)⟩ h
    · cases hf : NS.opOK p with
      | true => rfl
      | false => exact absurd ⟨o, b, hb, Or.inr (Or.inr ⟨p, hp, NS.opOK_eq_false.1 hf⟩)⟩ h
  · rintro h ⟨o, b, hb, hd⟩
    have hk := h o b hb
    unfold NS.blobOK at hk
    rw [Bool.and_eq_true, List.all_eq_true] at hk
    rcases hd with h1 | h1 | ⟨p, hp, h1⟩
    · rw [NS.finOK_eq_false.2 (Or.inl h1)] at hk; exact absurd hk.1 (by decide)
    · rw [NS.finOK_eq_false.2 (Or.inr h1)] at hk; exact absurd hk.1 (by decide)
    · have := hk.2 p hp
      rw [NS.opOK_eq_false.2 h1] at this; exact absurd this (by decide)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.not_bySub_iff
