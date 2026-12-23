import lemmas.Fin.FinGapC
import lemmas.Total.NeedKeepsI

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `Sound` and `Gap` of the instance from the named parts (track FIN, run eighteen)

The two tops of `lemmas/Fin/FinGapC.lean`, `soundG` and `gapG`, moved here on 2026-12-23 when (NEED-KEEPS) became a
theorem of the totality track (`needKeepsI`, `lemmas/Total/NeedKeepsI.lean`): the hypothesis `hN` is gone from both.
They cannot stay in `FinGapC.lean`: `lemmas/Total/NeedKeeps.lean` imports that file for `QRet.NeedKeeps`.

**The hypotheses of `gapG`, each with its owner**: `hd0`, `hpm`, `hls`, `hlf`, `hmf` (the pill link); `hhe`, `hrf`
(facts of the instance's `env`); `hsoft`, `hW`, `hWN` (RN1); `hF`, `hG` (the totality track; `hG` is `GhostKeeps`,
NAMED, NOT PROVED here, and on the same road as `hN`: with the clause `rd` in `GhostTab` (this head) the totality
track assembles `GhostKeeps libT pk` from its `ghostKeepsI` (`lemmas/Total/GhostKeepsI.lean`, which sits above
`FinGapC.lean` too), and `gapG` here then takes, in the place of `hG`, the one hypothesis `GhostScan pk` of that
file: the old entries of the ghost table stay `NaryOK` over the scan of a `%full` poke; owner: this track, by
`NaryOK` at the table of birth); `hO` (track OPT; its `optStepG`, `lemmas/Opt/OptStepInst.lean`, still takes (NEED-KEEPS) as
a premise, met by `(needKeepsI ..).toFin`); `hd`, `hf` (the two code clauses at the cache entry: this track forward,
the backward track backward, over RN1's law).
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

/-- **`Sound` of the instance at `InvG`**, from the step of the ghost table, (OPT), and the two code clauses at the
cache entry.  (NEED-KEEPS) is the totality track's `needKeepsI`, from premises this statement has. -/
theorem soundG (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hd : DireCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hf : FullCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :=
  sound_of_parts (pokeStepsG A0 hrf hsoft hW hWN hF hG (Total.needKeepsI A0 hrf hsoft hW hWN hF).toFin) (hO hd hf).1
    (hO hd hf).2

/-- **`Assembly.Gap` over a bridge, every field from a named part.**  The parts and their owners:
`hd0`, `hpm`, `hls`, `hlf`, `hmf` (the pill link: the pill's core reads as the empty state, the pill's Nock is the
poke, the library is the pill's); `hhe`, `hrf` (facts of the instance's `env`); `hsoft`, `hW`, `hWN` (RN1); `hF`,
`hG` (the totality track); `hO` (track OPT); `hd`, `hf` (the two code clauses at the cache entry: this track
forward, the backward track backward, over RN1's law). -/
theorem gapG (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hd : DireCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hf : FullCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) where
  pokeModel := hpm
  contract := sound_bridge B (soundG A0 hrf hsoft hW hWN hF hG hO hd hf)
  halting := halting_of B (fun st s f₁ f₂ hI => fullAnswersM (gul := A 0) A0 hhe hrf hsoft hW st s f₁ f₂ hI.1)
  invStart := invStart_of B hd0 ⟨invM_emptyN libT hot, _, ghostAt_emptyN A0 libT env fold frozen _ hot⟩
  invKept := invKept_of B (fun st r q p st' hI hp => by
    obtain ⟨hM, Q, hQ⟩ := hI
    obtain ⟨Q', hQ', hk⟩ := hG.fast st Q r q p st' hM hQ hp
    exact ⟨fastKeepsM A0 _ hM hp, Q', ghostAt_fast hQ hQ' hk⟩)
  libSlam := hls
  libFormat := hlf
  mookFormat := hmf

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.soundG
#print axioms Formalization.SkaModel.QRet.gapG
