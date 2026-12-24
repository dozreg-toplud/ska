import lemmas.Fin.FinGapC
import lemmas.Fin.FinRoot
import lemmas.Total.NeedKeepsI
import lemmas.Total.GhostKeepsI
import lemmas.Total.DireReg
import lemmas.Opt.OptStepInst

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the tops of the instance read (track FIN, runs eighteen and nineteen)

The tops of the instance stood here until 2026-12-23 (`soundG`, `gapG`, `soundGX`, `gapGX` at the invariant
`InvG` of `FinGapC.lean`, with `ghostKeepsG`, `direCode_of_con`, `fullCode_of_con`).  They were stated at ONE
library and ONE scry gate; the tops at the joint invariant (`InvGL`, `soundGL`, `gapGL`, `soundGXL`, `gapGXL`,
`lemmas/Fin/FinGapJ.lean`) replaced them, track OPT's `gapOpt` reads those, and the old statements were deleted.

What stays is what the new tops read:
* `needOf_opt_le`: the needs of the poke with `optArm passesH` hold in those of the poke with no `+optimize`;
* `DireCode.imp`, `FullCode.imp`: a code clause holds at a stronger invariant;
* `pokeSteps_and`: `PokeSteps` at an invariant and a predicate that the two pokes keep by itself.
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
theorem DireCode.imp {σ : Type} {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv Inv' : σ → Prop}
    (h : DireCode lib pk Inv) (hi : ∀ st, Inv' st → Inv st) : DireCode lib pk Inv' :=
  fun st b m p st' hI hp => h st b m p st' (hi st hI) hp

theorem FullCode.imp {σ : Type} {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv Inv' : σ → Prop}
    (h : FullCode lib pk Inv) (hi : ∀ st, Inv' st → Inv st) : FullCode lib pk Inv' :=
  fun st s f p st' hI hp => h st s f p st' (hi st hI) hp

/-- `PokeSteps` at an invariant, and a predicate that the two pokes keep by itself, give `PokeSteps` at both. -/
theorem pokeSteps_and {σ : Type} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv X : σ → Prop}
    (hs : PokeSteps pk Inv) (hX : PokeKeeps pk X) : PokeSteps pk (fun st => Inv st ∧ X st) where
  dire := fun st b m p st' hI hp =>
    ⟨⟨(hs.dire st b m p st' hI.1 hp).1, hX.dire st b m p st' hI.2 hp⟩, (hs.dire st b m p st' hI.1 hp).2⟩
  full := fun st s f p st' hI hp =>
    ⟨⟨(hs.full st s f p st' hI.1 hp).1, hX.full st s f p st' hI.2 hp⟩, (hs.full st s f p st' hI.1 hp).2⟩

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.needOf_opt_le
