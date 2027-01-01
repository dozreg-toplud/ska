import proofs.Sound.Optimizer.GapStatic
import proofs.Sound.Optimizer.GuardDriver
import proofs.Sound.Optimizer.CelLazy
import proofs.Sound.Optimizer.CelMono
import proofs.Total.WalkGivesOptimizerInput
import proofs.Sound.Backward.BwdToneCode
import proofs.Sound.Compile.FinNeedDetMJ

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `Sound` of the model of the poke, with `+optimize`

`soundOpt` is `soundGXL` (`proofs/Sound/Compile/FinSoundJoint.lean`) at the state predicate `StaticX`
(`proofs/Sound/Optimizer/GapStatic.lean`: every straight of the two caches has the static facts that `+optimize` relies
on).  `pokeKeepsStatic` says that the pokes keep `StaticX`.  What `soundGXL` takes is supplied here:

* `KeepsCache`, that what `+optimize` returns keeps the promises of the entry, is the theorem `keepsCache`
  (`proofs/Sound/Optimizer/GuardDriver.lean`).  It has no premise, because `+trim-trace-hints` checks the bracket of its
  input.
* `CelMember` is `celMember` (`proofs/Sound/Optimizer/CelLazy.lean`) and `CelMono` is `celMono`
  (`proofs/Sound/Optimizer/CelMono.lean`): the code of a compile has a cell annotation.
* The backward halves of the contract of the entries are `naryCodeBwdL`, `monoCodeBwdL`
  (`proofs/Sound/Backward/BwdToneCode.lean`), with `needDetMJ` (`proofs/Sound/Compile/FinNeedDetMJ.lean`).

What `soundOpt` leaves as hypotheses is supplied in `proofs/Sound/MainTheorem.lean`: the forward halves `NaryCodeFwdL`,
`MonoCodeFwdL`.  `WalkPre` and `WalkPreN` (the walk gives code with the input invariant of `+optimize`) are theorems
by `proofs/Total/WalkGivesOptimizerInput.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt
namespace QRetO

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **The pokes keep `StaticX`.**  The soft return is `softRetX_all` from `WalkPreN`. -/
theorem pokeKeepsStatic (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hW : WalkPre)
    (hWN : WalkPreN)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (StaticX (M := M) (H := H)) :=
  pokeKeepsQMI (memberQ_static hWN (coerceMid_of_softPre RunSpec.softPre) (softMid_of_ned RunSpec.softPre) pesMid
      (softRum_of_softPre RunSpec.softPre) pesFlat (celPrem_of (celMono hW) (celMember hWN)))
    (unaryP_static hW (celPrem_of (celMono hW) (celMember hWN))) A0 (softRetX_all hWN sccFuelX libT) hW hWN
    (finishOpt_of_softPre RunSpec.softPre) opt

/-- **`Sound` of the instance at `InvGL` and `StaticX`**, the distance (OPT) opened into its named pieces: `soundGXL`
(`proofs/Sound/Compile/FinSoundJoint.lean`) at `X := StaticX`. -/
theorem soundOpt (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool}
    (hW : WalkPre) (hWN : WalkPreN)
    (hT : TabLaws (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt)
    (hNF : NaryCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt)
    (hMF : MonoCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧
        StaticX st) :=
  have hNC := naryCodeL_of_halves hNF
    (naryCodeBwdL A0 (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) (needDetMJ _) hT.cover)
  have hMC := monoCodeL_of_halves hMF
    (monoCodeBwdL A0 (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) (needDetMJ _) hT.cover)
  soundGXL A0 hW hWN hT hNC hMC
    (pokeKeepsStatic A0 hW hWN _)
    (optStepGXL A0 hW hWN hT hNC hMC
      (pokeKeepsStatic A0 hW hWN _) (cacheOpt_static keepsCache))

end QRetO

end Opt
end SkaModel
end Formalization
