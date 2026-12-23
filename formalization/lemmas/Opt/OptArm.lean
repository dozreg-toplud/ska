import lemmas.Opt.SwitchSame
import lemmas.Total.OptPasses
import lemmas.Ska.OptAliasPlainDriver

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` of the poke model keeps the code (track OPT, run one, tasks 1 and 2)

The poke model of `lemmas/Total` answers with `optArm passesH` of the straight in the cache
(`lemmas/Total/PokeFuel.lean`, `OptPasses.lean`): the fuelled driver `Opt.optimizeF` at the passes
`passesH sfuel = ⟨aliasM pickH, trimGuard, TotOpt.Opt.switchChains sfuel⟩` on treaps (since the eighth Hoon round
the trim pass is the checked one, `lemmas/Ska/OptTrimGuard.lean`).  The old preservation theorem
`Opt.optimize_keeps_plain` (`lemmas/Ska/OptAliasPlainDriver.lean`) is about
`⟨aliasM pick, trimTraceHints, Opt.switchChains sfuel⟩` for any `pick` that picks a member of its list; its driver
fields (`driverHypR_of`) hold with the checked pass too (`DriverHyp.guard`).

* `passesH_eq`: `passesH sfuel` is `⟨aliasM pickH, trimGuard, Opt.switchChains sfuel⟩` (`switchChains_same`).
* **(O1)** `optimizeF_need`, `optArm_need`: `+optimize` keeps the need and the argument count, for ANY passes and
  with no hypothesis on the straight (the driver only replaces the blocks, `withBlocks`).
* **`optimizeH_keeps`, `optArmH_keeps`**: on a straight whose blocks have `Opt.OptIn` (the input invariant WITH
  the bracket clause `trimBr`), what `optArm passesH` returns `Keeps` the straight: the same need, argument count
  and parameters of block `0`, and on every entry with `EntryOK`, under every oracle, gate and state, exactly the
  same `execEntry`, with `EntryOK` of the result.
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
    · rw [if_pos hc] at h
      obtain ⟨a', b'⟩ := optLoop_need n h
      exact ⟨a'.trans a, b'.trans b⟩
    · rw [if_neg hc] at h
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
treap, `lemmas/Total/OptPick.lean`). -/
theorem passesH_eq (sf : Nat) :
    Total.passesH sf = ⟨aliasM Total.pickH, trimGuard, switchChains sf⟩ := by
  unfold Total.passesH
  congr 1
  funext bl
  exact switchChains_same sf bl

theorem headD_mem (l : List Nat) (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

/-- **The model of `+optimize` of the poke keeps the code**, at every pair of fuels at which it returns. -/
theorem optimizeH_keeps {F sf : Nat} {s s' : Straight TM} (hin : OptIn s.blocks)
    (h : Total.optimizeH F sf s = some s') : Keeps s s' := by
  unfold Total.optimizeH at h
  rw [passesH_eq] at h
  exact optimize_keeps ((driverHypR_of (P := ⟨aliasM Total.pickH, trimTraceHints, switchChains sf⟩)
    Total.pickH_mem rfl rfl rfl).guard rfl KeepsB.refl) (optIn_iff.mp hin) h

/-- **The arm of the poke model keeps the code**: on a straight with `OptIn`, what `optArm passesH` returns has
the need, the argument count and the block-`0` parameters of the straight, and under every oracle, gate, state,
values and trace with `EntryOK` of the straight it runs to exactly the same result, with `EntryOK` again. -/
theorem optArmH_keeps {s s' : Straight TM} (hin : OptIn s.blocks) (h : Total.optArm Total.passesH s = some s') :
    Keeps s s' := by
  obtain ⟨F, sf, h⟩ := optArm_some h
  exact optimizeH_keeps hin h

end Opt
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Opt.optimizeF_need
#print axioms Formalization.SkaModel.Opt.optArm_need
#print axioms Formalization.SkaModel.Opt.optimizeH_keeps
#print axioms Formalization.SkaModel.Opt.optArmH_keeps
