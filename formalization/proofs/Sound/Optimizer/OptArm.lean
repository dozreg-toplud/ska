import proofs.Sound.Optimizer.OptSwitch
import proofs.Total.OptPasses
import proofs.Sound.Optimizer.OptAliasPlainDriver

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` of the poke model keeps the code

The poke model of `proofs/Total` answers with `optArm passesH` of the straight in the cache
(`proofs/Total/PokeFuel.lean`, `OptPasses.lean`): the fuelled driver `Opt.optimizeF` at the passes
`passesH sfuel = ⟨aliasM pickH, trimGuard, Opt.switchChains sfuel⟩` on treaps (the trim pass is
`trimTraceHints` of `proofs/Sound/Optimizer/OptTrim.lean` under the name `trimGuard`).  The theorems of
`proofs/Sound/Optimizer/OptAliasPlainDriver.lean` are about
`⟨aliasM pick, trimTraceHints, Opt.switchChains sfuel⟩` for any `pick` that picks a member of its list.


* `passesH_eq`: `passesH sfuel` is `⟨aliasM pickH, trimGuard, Opt.switchChains sfuel⟩`.
* **(O1)** `optimizeF_need`, `optArm_need`: `+optimize` keeps the need and the argument count, for ANY passes and
  with no hypothesis on the straight (the driver only replaces the blocks, `withBlocks`).
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- One round keeps the need and the argument count. -/
theorem optimizeOnce_need {fuel : Nat} {P : Passes Map} {s : Straight Map} {r : Bool × Straight Map}
    (h : optimizeOnce fuel P s = some r) : r.2.need = s.need ∧ r.2.nargs = s.nargs := by
  unfold optimizeOnce at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The loop keeps the need and the argument count. -/
theorem optLoop_need {fuel : Nat} {P : Passes Map} : ∀ (n : Nat) {s s' : Straight Map},
    optLoop fuel P n s = some s' → s'.need = s.need ∧ s'.nargs = s.nargs
  | 0, _, _, h => by simp [optLoop] at h
  | n + 1, s, s', h => by
    simp only [optLoop] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, b⟩ := optimizeOnce_need hr
    by_cases hc : r.1 = true
    · rw [ite_eq_left hc] at h
      obtain ⟨a', b'⟩ := optLoop_need n h
      exact ⟨a'.trans a, b'.trans b⟩
    · rw [ite_eq_right hc] at h
      cases h; exact ⟨a, b⟩

/-- **(O1): `+optimize` keeps the need and the argument count**, for any passes. -/
theorem optimizeF_need {fuel : Nat} {P : Passes Map} {s s' : Straight Map} (h : optimizeF fuel P s = some s') :
    s'.need = s.need ∧ s'.nargs = s.nargs := by
  unfold optimizeF at h
  obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bl, -, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact optLoop_need (s' := s1) _ h1

/-- What the arm `optArm` returns, the driver returns at some fuels. -/
theorem optArm_some {Ps : Nat → Passes Map} {s s' : Straight Map} (h : Total.optArm Ps s = some s') :
    ∃ F sf, optimizeF F (Ps sf) s = some s' := by
  unfold Total.optArm at h
  split at h
  · exact ⟨_, _, h⟩
  · cases h

/-- **(O1) at the arm of the poke model.** -/
theorem optArm_need {Ps : Nat → Passes Map} {s s' : Straight Map} (h : Total.optArm Ps s = some s') :
    s'.need = s.need ∧ s'.nargs = s.nargs := by
  obtain ⟨F, sf, h⟩ := optArm_some h
  exact optimizeF_need h

end Gen

/-- **The passes of the poke model are the passes of the old preservation theorem**, at the pick `Total.pickH` (the root of the set's
treap, `proofs/Total/OptPick.lean`). -/
theorem passesH_eq (sf : Nat) :
    Total.passesH sf = ⟨aliasM Total.pickH, trimGuard, switchChains sf⟩ := rfl

theorem headD_mem (l : List Nat) (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

end Opt
end SkaModel
end Formalization
