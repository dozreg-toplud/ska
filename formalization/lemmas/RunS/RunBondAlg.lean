import lemmas.RunS.RunEntStep
import lemmas.RunS.RunSoftGate
import lemmas.RunS.RunBondStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The pure facts of (BOND-POS) (track RN1, Fable 5.2, thirty-fourth run, 2026-12-21)

**`bAlg : BAlg`**: the facts about nodes and needs that the gates of (BOND-POS) take as a hypothesis
(`RunHop.lean`) are theorems.  `ShapeE.below_mem`, `under_one_all`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem under_one_all : ∀ n, 1 ≤ n → under 1 n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases e : n = 1
    · subst e; exact under_refl 1
    · exact (under_iff (Nat.le_refl 1) n).2 (Or.inr ⟨by omega, ih (n / 2) (by omega) (by omega)⟩)

/-- A register that stands strictly below the top of the part of the callee's need at the node of a record or
of an entry is a register of its need, when its prefix is not 0 ((ENT-SHAPE) read along the prefix). -/
theorem ShapeE.below_mem {cn : Need} {node : Nat} (hn : node ≠ 0) : ∀ (e : Need) (pre : Nat), pre ≠ 0 →
    ShapeE cn node e pre → ∀ y, BelowAt cn 1 node y → y ∈ flattenNeed e
  | Need.pair h t, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · have := ShapeE.below_mem hn h (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_append]; exact Or.inl this
    · have := ShapeE.below_mem hn t (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_append]; exact Or.inr this
  | Need.both r h t, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · have := ShapeE.below_mem hn h (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl this)
    · have := ShapeE.below_mem hn t (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr this)
  | Need.none, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | h1
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
  | Need.this r, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨_, h1⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · exact absurd (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb) (by simp [innerRegs])
  | Need.lax g r h t, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨_, h1⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · exact absurd (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb) (by simp [innerRegs])

/-- **The pure facts that the gates of (BOND-POS) take are theorems.** -/
theorem bAlg : BAlg where
  refl := under_refl
  one := under_one_all
  up := BelowAt.up
  nmem := fun _ _ _ _ h => not_belowAt_of_not_mem h
  apart := fun _ _ _ _ hnd hr hk hap => hr.not_below_apart hnd hk hap
  below := fun _ _ e pre y hn hp hs hb => ShapeE.below_mem hn e pre hp hs y hb
  sub := fun _ _ _ h hn => h.sub hn

end Formalization.SkaModel.RunSpec
