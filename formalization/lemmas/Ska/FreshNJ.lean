import lemmas.Ska.DownParVSteps
import lemmas.Ska.RawInvCQ

/-!
# `FreshNJ`: steps that keep the old blocks and put fresh blocks that pass nothing (track C9b)

Moved here from `Ska/DownParVPes.lean` (track C3) so that the run calculus's neutral class `NC`
(`Ska/RawInvCLKURunS.lean`) can carry it as a field: every neutral step of the run keeps the blocks
below `bo` (parameters and end) and its new blocks' jumps pass nothing, which is what `DPV` needs of
it (`downParV_freshNJ`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A run that keeps the old blocks and puts fresh blocks that pass nothing**: from a state whose
labels are below `bo`, `bo` grows, the labels stay below it, every label below the old `bo` keeps its
block's parameters and end (or its lack of a block), and every block from the old `bo` on passes
nothing. -/
def FreshNJ {α : Type} (m : CM Map α) : Prop :=
  ∀ g x g', LabLt g → m g = some (x, g') → g.bo ≤ g'.bo ∧ LabLt g' ∧
    (∀ k, k < g.bo → SameAt k g.blocks g'.blocks) ∧
    ∀ k b, HoonMap.get g'.blocks k = some b → g.bo ≤ k → ∀ j ∈ getJmps b.fin, j.args = []

namespace FreshNJ

/-- A bind whose second part is `FreshNJ` at every answer `E` of the first (`bind'` at `E := True`). -/
theorem bindE {α β : Type} {m : CM Map α} {f : α → CM Map β} {E : α → Prop} (hm : FreshNJ m)
    (hE : ∀ g x g', m g = some (x, g') → E x) (hf : ∀ a, E a → FreshNJ (f a)) : FreshNJ (m >>= f) := by
  intro g x g' hl h
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b1, l1, s1, n1⟩ := hm g a g1 hl h1
  obtain ⟨b2, l2, s2, n2⟩ := hf a (hE g a g1 h1) g1 x g' l1 h2
  refine ⟨Nat.le_trans b1 b2, l2, fun k hk => (s1 k hk).trans (s2 k (Nat.lt_of_lt_of_le hk b1)), ?_⟩
  intro k b hb hk
  by_cases hk1 : k < g1.bo
  · cases e : HoonMap.get g1.blocks k with
    | none => rw [(s2 k hk1).2 e] at hb; cases hb
    | some b1' =>
      obtain ⟨b', hb', -, hf'⟩ := (s2 k hk1).1 b1' e
      rw [hb] at hb'; cases hb'
      rw [hf']; exact n1 k b1' e hk
  · exact n2 k b hb (Nat.le_of_not_lt hk1)

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : FreshNJ m) (hf : ∀ a, FreshNJ (f a)) :
    FreshNJ (m >>= f) :=
  bindE (E := fun _ => True) hm (fun _ _ _ _ => trivial) fun a _ => hf a

theorem pure' {α : Type} (a : α) : FreshNJ (pure a : CM Map α) := by
  intro g x g' hl h
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨Nat.le_refl _, hl, fun k _ => SameAt.refl _ _, fun k b hb hk => absurd (hl k b hb) (Nat.not_lt.mpr hk)⟩

theorem crash {α : Type} : FreshNJ (crashM : CM Map α) := fun _ _ _ _ h => by cases h

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : FreshNJ a) (hb : FreshNJ b) :
    FreshNJ (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A quiet step (no new label, every block keeps its parameters and end). -/
theorem ofQM {α : Type} {m : CM Map α} (hm : QM m) : FreshNJ m := by
  intro g x g' hl h
  have hq := hm.q g x g' h
  have s := sameAt_of_quiet hq hl
  refine ⟨Nat.le_of_eq hq.2.symm, fun k b hb => ?_, fun k _ => s k, fun k b hb hk => ?_⟩
  · cases e : HoonMap.get g.blocks k with
    | none => rw [(s k).2 e] at hb; cases hb
    | some b0 => rw [hq.2]; exact hl k b0 e
  · cases e : HoonMap.get g.blocks k with
    | none => rw [(s k).2 e] at hb; cases hb
    | some b0 => exact absurd (hl k b0 e) (Nat.not_lt.mpr hk)

/-- `+emit` of a block whose jumps pass nothing. -/
theorem emit' {b : Blob} (hb : ∀ j ∈ getJmps b.fin, j.args = []) : FreshNJ (emit b : CM Map Nat) := by
  intro g x g' hl h
  rw [emit_apply] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have get_lt : ∀ k, k < g.bo → HoonMap.get (g.emitted b).blocks k = HoonMap.get g.blocks k := fun k hk => by
    simp only [Gen.emitted]; split
    · rfl
    · rw [HoonMap.get_put, if_neg (by omega)]
  refine ⟨by simp [Gen.emitted], fun k b' hb' => ?_, fun k hk => sameAt_of_get (get_lt k hk), fun k b' hb' hk => ?_⟩
  · simp only [Gen.emitted] at hb' ⊢
    split at hb'
    · have := hl k b' hb'; omega
    · rw [HoonMap.get_put] at hb'; split at hb'
      · omega
      · have := hl k b' hb'; omega
  · simp only [Gen.emitted] at hb'
    split at hb'
    · exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)
    · rw [HoonMap.get_put] at hb'; split at hb'
      · cases hb'; exact hb
      · exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)

theorem foldlM' {α β : Type} {F : α → β → CM Map α} (hF : ∀ a b, FreshNJ (F a b)) :
    ∀ (l : List β) (init : α), FreshNJ (l.foldlM F init : CM Map α)
  | [], init => by rw [List.foldlM_nil]; exact pure' init
  | b :: l, init => by rw [List.foldlM_cons]; exact bind' (hF init b) fun a => foldlM' hF l a

end FreshNJ

#check @FreshNJ
#check @FreshNJ.bindE

end Raw
end SkaModel
end Formalization
