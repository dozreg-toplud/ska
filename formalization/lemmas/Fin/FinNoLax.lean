import lemmas.Fin.FinBake

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `ned-final` holds no `%lax` (track FIN, 2026-12-17)

The need that `+collapse-shape` hands to `+coerce-lazy`, to `+bake-need` and to `+to-straight` (`ned-final`) holds
no `%lax` part: `+shape-collapse` (Hoon line 8112) ends in `(lax-out .. &)`, `+lax-out` (7948) turns every `%lax`
into `[%this ~]`, and `+need-ord-alloc-regs` (6743) makes a `%lax` need of a `%lax` shape only.

The LAZY need that `+coerce-lazy` gets beside it (`laz.nex`, the sure need and the entries) CAN hold a `%lax`: it
is the need that the lazy blocks past a fork have of the fork's product (`+lerf`, Hoon 4897), and a branch that
hands on a part of its subject hands that need on to the subject.  See the report of the track, section 12, for a
hand-built nomm that has one, and the executed row. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap consOrd)
open Lazy

/-- A shape without a `%lax` part. -/
def NoLaxO : NeedOrd → Prop
  | NeedOrd.lax _ _ => False
  | NeedOrd.pair p q => NoLaxO p ∧ NoLaxO q
  | NeedOrd.both p q => NoLaxO p ∧ NoLaxO q
  | NeedOrd.none => True
  | NeedOrd.this => True

theorem consOrd_noLax {a b : NeedOrd} (ha : NoLaxO a) (hb : NoLaxO b) : NoLaxO (consOrd a b) := by
  unfold consOrd
  split
  · exact True.intro
  · exact ⟨ha, hb⟩

theorem uniBoth_noLax {a b : NeedOrd} (ha : NoLaxO a) (hb : NoLaxO b) : NoLaxO (uniBoth a b) := by
  have h := consOrd_noLax ha hb
  unfold uniBoth
  cases hc : consOrd a b with
  | pair p q => rw [hc] at h; exact h
  | none => exact True.intro
  | this => exact True.intro
  | both _ _ => exact True.intro
  | lax _ _ => exact True.intro

/-- `+lax-out` with `&` leaves no `%lax`. -/
theorem laxOut_noLax : ∀ o : NeedOrd, NoLaxO (laxOut true o)
  | NeedOrd.none => True.intro
  | NeedOrd.this => True.intro
  | NeedOrd.lax _ _ => True.intro
  | NeedOrd.pair p q => consOrd_noLax (laxOut_noLax p) (laxOut_noLax q)
  | NeedOrd.both h t => uniBoth_noLax (laxOut_noLax h) (laxOut_noLax t)

theorem noLax_of_ord : ∀ l : Need, NoLaxO (needToOrd l) → noLax l = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair p q, h => by
    show (noLax p && noLax q) = true
    rw [noLax_of_ord p h.1, noLax_of_ord q h.2]; rfl
  | Need.both _ p q, h => by
    show (noLax p && noLax q) = true
    rw [noLax_of_ord p h.1, noLax_of_ord q h.2]; rfl
  | Need.lax _ _ _ _, h => h.elim

theorem shapeCol_noLax {fuel : Nat} {laz : Lazy LS} {less : Cape} {ord : NeedOrd}
    (h : shapeCol fuel laz less = some ord) : NoLaxO ord := by
  unfold shapeCol at h
  cases h1 : l2i laz with
  | none => rw [h1] at h; cases h
  | some i1 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : i12 less i1 with
    | none => rw [h2] at h; cases h
    | some intr =>
      rw [h2] at h
      simp only [Option.bind_some] at h
      cases h3 : inter2Collapse fuel intr less with
      | none => rw [h3] at h; cases h
      | some x =>
        rw [h3] at h
        have h' : some (laxOut true x) = some ord := h
        cases h'
        exact laxOut_noLax x

/-- **`ned-final` holds no `%lax`**: by `+lax-out` at the end of `+shape-collapse`. -/
theorem MemberSteps.noLax {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) : noLax S.nedF = true := by
  have h := S.col
  unfold collapseShapeS at h
  split at h
  · cases h
  · cases hs : shapeColT S.nex.laz S.cape with
    | none => rw [hs] at h; cases h
    | some ord =>
      rw [hs] at h
      cases ha : needOrdAllocRegs ord S.s1.g with
      | none => simp [ha] at h
      | some x =>
        obtain ⟨l, g'⟩ := x
        simp [ha] at h
        obtain ⟨e1, e2⟩ := h
        obtain ⟨_, _, _, _, hord, _⟩ := alloc_sem ord S.s1.g g' l ha
        have key : RunSpec.noLax l = true := noLax_of_ord l (by rw [hord]; exact shapeCol_noLax hs)
        rw [e1] at key
        exact key

end Formalization.SkaModel.RunSpec
