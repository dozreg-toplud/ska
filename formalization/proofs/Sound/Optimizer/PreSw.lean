import proofs.Sound.Optimizer.LastRound
import proofs.Sound.Optimizer.GuardDriver
import proofs.Sound.Optimizer.SaneInv
import proofs.Total.OptPassesTot

/-!
# What the loop of `+optimize` hands to `+switch-chains`

`PreSw n bl`: the invariant of totality (`TotInv`), the structural invariant (`StInv`: a rank that falls along
every jump, every jump to a block, with as many arguments as its target has parameters, none from a test), no
definition of a register below `n` at a reached block (`ArgsFree`), and every block reached (`AllReach`).

* `driverHypX`: every pass of the driver, at any fuel at which it returns, keeps `TotInv`, `StInv` and
  `ArgsFree` (the fields of `driverHypK_of` with `hops_inv_step`, `rub_inv_step`, `mid_inv_step`, `aliasM_step`,
  `stInv_shape`, `dead_step`, and the `DefsBack` of each pass).
* **`optLoop_preSw`**: the loop, where it returns, takes blocks with `TotInv`, `StInv` and `ArgsFree` to blocks
  with `PreSw`.
* **`optArm_parts`**: what the arm of the poke model returns on a straight with `OptOK` and `ArgsFree` is
  `+switch-chains` of blocks with `PreSw`.
* `SwitchSane`: `+switch-chains` takes blocks with `PreSw` to blocks with `SaneInv`.  NOT proved here.
  **`optArm_sane`**: with it, the arm returns code with `SaneInv`, which passes `+eval-sane`
  (`evalSane_of_inv`, `proofs/Link/Interpreter/SaneOf.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **What the loop of `+optimize` hands to `+switch-chains`.** -/
structure PreSw (n : Nat) (bl : Map Blob) : Prop where
  tot : TotInv bl
  st : ∃ (ρ : Nat → Nat) (L : List Nat), TotOpt.StInv ρ L bl
  args : ArgsFree n bl
  all : AllReach bl

/-- **Every pass of the driver keeps `TotInv`, `StInv` and `ArgsFree`**, at any fuel, where it returns. -/
theorem driverHypX {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard)
    (hsw : P.switch = switchChains sfuel) (ρ : Nat → Nat) (L : List Nat) (N : Nat) :
    DriverHyp fuel P (fun bl => TotInv bl ∧ TotOpt.StInv ρ L bl ∧ ArgsFree N bl) TopoInvR :=
  have D : DriverHyp fuel P TotInv TopoInvR := driverHypK_of hpick ha hsw (ht ▸ trimField_guard)
  { topo := fun bl topo hb h => D.topo bl topo hb.1 h
    hops := fun bl topo rev ch bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.hops bl topo rev ch bl' hb.1 hi h
      exact ⟨k, ⟨d, (TotOpt.hops_inv_step hb.2.1 hi.1 h).1, hb.2.2.back (hops_defsBack hb.1.1 hi.1 h)⟩, t⟩
    rub := fun bl topo rev ch bl' hb h => by
      obtain ⟨k, d, t⟩ := D.rub bl topo rev ch bl' hb.1 h
      exact ⟨k, ⟨d, (TotOpt.rub_inv_step hb.2.1 h).1, hb.2.2.back (rub_defsBack h)⟩, t⟩
    middle := fun bl topo rev ch bl' hb h => by
      obtain ⟨k, d, t⟩ := D.middle bl topo rev ch bl' hb.1 h
      exact ⟨k, ⟨d, (TotOpt.mid_inv_step hb.2.1 h).1, hb.2.2.back (mid_defsBack h)⟩, t⟩
    alias := fun n bl topo rev f bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.alias n bl topo rev f bl' hb.1 hi h
      have h' := h
      rw [ha] at h'
      exact ⟨k, ⟨d, (TotOpt.aliasM_step hb.2.1 hi h').1, hb.2.2.back (aliasM_defsBack hi h')⟩, t⟩
    trim := fun bl topo rev bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.trim bl topo rev bl' hb.1 hi h
      have h' := h
      rw [ht] at h'
      refine ⟨k, ⟨d, ?_, hb.2.2.back (trimGuard_defsBack h')⟩, t⟩
      rcases trimGuard_cases h' with ⟨_, _, _, h2⟩ | ⟨e, -⟩
      · obtain ⟨hs, hk⟩ := trim_shape h2
        exact (TotOpt.stInv_shape hb.2.1 hs hk).1
      · subst e; exact hb.2.1
    dead := fun bl topo rev bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.dead bl topo rev bl' hb.1 hi h
      exact ⟨k, ⟨d, (TotOpt.dead_step hb.2.1 hi.1 h).1, hb.2.2.back (dead_defsBack hi.1.1 h)⟩, t⟩
    switch := fun bl bl' hb h => D.switch bl bl' hb.1 h }

/-- **The loop of `+optimize` returns blocks with `PreSw`.** -/
theorem optLoop_preSw {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard)
    (hsw : P.switch = switchChains sfuel) {ρ : Nat → Nat} {L : List Nat} {N n : Nat} {s s' : Straight Map}
    (hT : TotInv s.blocks) (hI : TotOpt.StInv ρ L s.blocks) (hA : ArgsFree N s.blocks)
    (h : optLoop fuel P n s = some s') : PreSw N s'.blocks := by
  have H := driverHypX (fuel := fuel) hpick ha ht hsw ρ L N
  obtain ⟨-, j⟩ := optLoop_keeps H n s s' ⟨hT, hI, hA⟩ h
  exact ⟨j.1, ⟨ρ, L, j.2.1⟩, j.2.2, optLoop_allReach H ha ht n s s' ⟨hT, hI, hA⟩ h⟩

end Gen

/-- **What the arm of the poke model returns** on a straight with `OptOK` and `ArgsFree`: `+switch-chains`, at
some fuel, of blocks with `PreSw`, in a straight with the need and the argument count of the input. -/
theorem optArm_parts {s s' : Straight TM} (hok : Total.OptOK s) (hA : ArgsFree s.nargs s.blocks)
    (ho : Total.optArm Total.passesH s = some s') :
    ∃ (sf : Nat) (bl : TM Blob), PreSw s.nargs bl ∧ switchChains sf bl = some s'.blocks ∧ s'.nargs = s.nargs := by
  obtain ⟨ρ, L, hI, hJ, -⟩ := hok
  obtain ⟨F, sf, h⟩ := optArm_some ho
  have hT : TotInv s.blocks := ⟨⟨hJ.1.1, trivial⟩, defFirst_same hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  simp only [optimizeF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨s1, h1, bl', hsw, rfl⟩ := h
  have hP : PreSw s.nargs s1.blocks :=
    optLoop_preSw (sfuel := sf) (P := Total.passesH sf) Total.pickH_mem rfl rfl rfl hT hI hA h1
  exact ⟨sf, s1.blocks, hP, hsw, (optLoop_need _ h1).2⟩

/-- **`+switch-chains` takes blocks with `PreSw` to blocks with `SaneInv`.**  Not proved. -/
def SwitchSane : Prop :=
  ∀ (n sf : Nat) (bl bl' : TM Blob), PreSw n bl → switchChains sf bl = some bl' → SaneInv n bl'

/-- **The arm of the poke model returns code with `SaneInv`**, given `SwitchSane`, on a straight with `OptOK`
and `ArgsFree`. -/
theorem optArm_sane (hS : SwitchSane) {s s' : Straight TM} (hok : Total.OptOK s)
    (hA : ArgsFree s.nargs s.blocks) (ho : Total.optArm Total.passesH s = some s') :
    SaneInv s'.nargs s'.blocks := by
  obtain ⟨sf, bl, hP, hsw, hn⟩ := optArm_parts hok hA ho
  rw [hn]
  exact hS _ sf bl _ hP hsw

end Opt
end SkaModel
end Formalization
