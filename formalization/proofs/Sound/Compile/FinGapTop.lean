import proofs.Sound.Compile.FinGhostTab
import proofs.Sound.Compile.FinRoot
import proofs.Total.NeedKeepsI
import proofs.Total.GhostKeepsI
import proofs.Total.DireReg
import proofs.Sound.Optimizer.OptStepInst

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Facts about the steps of the pokes that the instance reads

* `needOf_opt_le`: the needs of the poke with `optArm passesH` hold in those of the poke with no `+optimize`;
* `DireCode.imp`, `FullCode.imp`: a code clause holds at a stronger invariant;
* `pokeSteps_and`: `PokeSteps` at an invariant and a predicate that the two pokes keep by itself.

The statements about the instance are at the joint invariant of `proofs/Sound/Compile/FinSoundJoint.lean`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- The needs of the poke with no `+optimize` hold those of the poke with `optArm passesH` (`optArm_need`). -/
theorem needOf_opt_le {A : Arms M TM (JX M Total.Regs) H (CRX M)} (st : StX M H) :
    needOf (pokeSF A (optArm passesH)) st ≤ needOf (pokeSF A some) st := by
  intro a m x hx
  obtain ⟨b', c1, new, st1, hp1, hc1⟩ := needOf_some hx
  simp only [pokeSF] at hp1
  cases hcs1 : compileStepF A (optArm passesH) st a m with
  | none => rw [hcs1] at hp1; cases hp1
  | some q1 =>
    obtain ⟨c2, st2⟩ := q1
    rw [hcs1] at hp1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp1
    obtain ⟨hpr, rfl⟩ := hp1
    cases hpr
    obtain ⟨c3, hc3, ho3⟩ := Opt.compileStepF_split hcs1
    have hps : pokeSF A some st (Ovum.dire a m) = some (Prod.ir a c3 (Noun.atom 0), st2) := by
      simp only [pokeSF, hc3, Option.map_some]
    rw [needOf_of_poke hps, ← hc1, (Opt.optArm_need ho3).1]

/-! ## One more state predicate beside the invariant -/

/-- A code clause holds at a stronger invariant. -/
theorem DireCode.imp {σ : Type} {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {tab : σ → RetsOf}
    {Inv Inv' : σ → Prop} (h : DireCode lib pk tab Inv) (hi : ∀ st, Inv' st → Inv st) : DireCode lib pk tab Inv' :=
  fun st b m p st' hI hp => h st b m p st' (hi st hI) hp

theorem FullCode.imp {σ : Type} {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {tab : σ → RetsOf}
    {Inv Inv' : σ → Prop} (h : FullCode lib pk tab Inv) (hi : ∀ st, Inv' st → Inv st) : FullCode lib pk tab Inv' :=
  fun st s f p st' hI hp => h st s f p st' (hi st hI) hp

/-- `PokeSteps` at an invariant, and a predicate that the two pokes keep by itself, give `PokeSteps` at both. -/
theorem pokeSteps_and {σ : Type} {pk : σ → Ovum → Option (Prod TM × σ)} {rets tab : σ → RetsOf}
    {Inv X : σ → Prop} (hs : PokeSteps pk rets tab Inv) (hX : PokeKeeps pk X) :
    PokeSteps pk rets tab (fun st => Inv st ∧ X st) where
  dire := fun st b m p st' hI hp =>
    ⟨⟨(hs.dire st b m p st' hI.1 hp).1, hX.dire st b m p st' hI.2 hp⟩, (hs.dire st b m p st' hI.1 hp).2⟩
  full := fun st s f p st' hI hp =>
    ⟨⟨(hs.full st s f p st' hI.1 hp).1, hX.full st s f p st' hI.2 hp⟩, (hs.full st s f p st' hI.1 hp).2⟩
  direR := fun st b m p st' hI hp => hs.direR st b m p st' hI.1 hp
  fullR := fun st s f p st' hI hp => hs.fullR st s f p st' hI.1 hp
  direT := fun st b m p st' hI hp => hs.direT st b m p st' hI.1 hp
  fullT := fun st s f p st' hI hp => hs.fullT st s f p st' hI.1 hp
  agr := fun st hI => hs.agr st hI.1
  direK := fun st b p st' hI hp => hs.direK st b p st' hI.1 hp

end QRet
end SkaModel
end Formalization
