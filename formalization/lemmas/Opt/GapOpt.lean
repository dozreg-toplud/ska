import lemmas.Opt.GapStatic
import lemmas.Opt.CelLazy
import lemmas.Opt.CelMono
import lemmas.Total.WalkPreNRest
import lemmas.Bwd.BwdToneCode
import lemmas.Fin.FinNeedDetMJ

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track OPT: `Assembly.Gap` of the instance with the distance (OPT) opened into its named pieces

FIN's `gapGXL` (`lemmas/Fin/FinGapJ.lean`, the top at the joint invariant since 2026-12-23) takes the distance
(OPT) as ONE hypothesis `hO : OptStep ..` at the invariant `fun st => InvGL libT pk st ∧ X st`, for a state
predicate `X` that the pokes keep.  Here `X` is `StaticX` (`lemmas/Opt/GapStatic.lean`, which holds the statements
and the way from them to `CacheOpt`).

**`gapOpt`** is `gapGXL` at this `X`: its hypothesis list has no `hO`, no `FinishOpt`, no soft return (FIN's
`softRetX_all` from `SoftPre`, `WalkPreN` and the named `RetGapS3`) and no `GhostKeeps`, but the pieces under them:
`KeepsCache` alone (NAMED, not proved, a statement at the states of the pokes; the pair `BrPrem` / `AliasBrU` that
stood in its place for some hours of 2026-12-23 was rolled back in run four: `AliasBrU` is FALSE, the witness is in
its doc comment in `lemmas/Ska/OptBrUDriver.lean`).  `soundOpt` is the same instance of `soundGXL`.  `SoftPre` is no binder since
2026-12-23: it is FIN's theorem `RunSpec.softPre` (`lemmas/Fin/FinSoftStatic.lean`).  **`CelMember` is no binder
since run three**: it is `celMember hWN` (`lemmas/Opt/CelLazy.lean`: `CelLazy` from the walk field `cel` of
`PreOptN` and the fronts of `+coerce-lazy`, `PesCel` from the state invariant of `+coerce-soft`).  **`CelMono` is no
binder either**: it is `celMono hW` (`lemmas/Opt/CelMono.lean`: the fronts of `+kerf` and the walk field `cel` of
`PreOpt`, whose second case carries the conjunct `r ∉ entRegs nex o` since the same commit: an obligation of
`WalkPre`, executed and read off `monoTryLoop`, not proved).  **The two walk binders of `gapOpt` are the rest forms**
(`lemmas/Total/WalkPreNRest.lean`, TOT's carries `walkPre_of_rest`, `walkPreN_of_rest`): `hW : Total.WalkPreRest`
(three fields of `PreOpt` left: `proxy`, `view`, `cel`) and `hWN : Total.WalkPreNRest` (five fields of `PreOptN`
left: `proxy`, `args`, `view`, `psrc`, `cel`).  **The two code laws of `gapOpt` are their forward halves**
(`lemmas/Bwd/BwdToneCode.lean`): `hNF : NaryCodeFwdL`, `hMF : MonoCodeFwdL`.  The backward halves are theorems
outright: BWD's `naryCodeBwdL`, `monoCodeBwdL` give them from the walk premises and (NEED-DET-M), and (NEED-DET-M)
is FIN's theorem `needDetMJ` with no hypothesis (`lemmas/Fin/FinNeedDetMJ.lean`; the binder `hM : NeedDetMJ` stood
here for one commit of run four).  `soundOpt` takes the same two binders; it keeps the full `WalkPre` / `WalkPreN`
(no caller of the top reads it).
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

/-- **The pokes keep `StaticX`.**  The soft return is FIN's `softRetX_all` from `SoftPre`, `WalkPreN` and
(RET-GAP). -/
theorem pokeKeepsStatic (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hW : WalkPre)
    (hWN : WalkPreN) (hRG : RetGapS3)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (StaticX (M := M) (H := H)) :=
  pokeKeepsQMI (memberQ_static hWN (coerceMid_of_softPre RunSpec.softPre) (softMid_of_ned RunSpec.softPre) pesMid
      (softRum_of_softPre RunSpec.softPre) pesFlat (celPrem_of (celMono hW) (celMember hWN)))
    (unaryP_static hW (celPrem_of (celMono hW) (celMember hWN))) A0 hrf (softRetX_all hWN hRG sccFuelX libT) hW hWN
    (finishOpt_of_softPre RunSpec.softPre) opt

/-- **`Sound` of the instance at `InvGL` and `StaticX`**, the distance (OPT) opened into its named pieces:
FIN's `soundGXL` (`lemmas/Fin/FinGapJ.lean`) at `X := StaticX`. -/
theorem soundOpt (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hW : WalkPre) (hWN : WalkPreN) (hRG : RetGapS3)
    (hNF : NaryCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMF : MonoCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hK : KeepsCache (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧
        StaticX st) :=
  have hNC := naryCodeL_of_halves hNF
    (naryCodeBwdL A0 (softRetX_all hWN hRG sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) (needDetMJ _))
  have hMC := monoCodeL_of_halves hMF
    (monoCodeBwdL A0 (softRetX_all hWN hRG sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) (needDetMJ _))
  soundGXL A0 hrf hW hWN hRG hNC hMC
    (pokeKeepsStatic A0 hrf hW hWN hRG _)
    (optStepGXL A0 hrf hW hWN hRG hNC hMC
      (pokeKeepsStatic A0 hrf hW hWN hRG _) (cacheOpt_static hK))

/-- **`Assembly.Gap` of the instance at `InvGL` and `StaticX`**: FIN's `gapGXL` (`lemmas/Fin/FinGapJ.lean`) with
the distance (OPT) opened into its named pieces.  No `hO`, no `FinishOpt`, no soft return: the binder list is the
list of what is left. -/
theorem gapOpt (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest)
    (hRG : RetGapS3)
    (hNF : NaryCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMF : MonoCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hK : KeepsCache (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (fun st => InvGL (M := M) (H := H) libT
        (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ StaticX st)) :=
  have hW := Total.walkPre_of_rest hW
  have hWN := Total.walkPreN_of_rest hWN
  have hNC := naryCodeL_of_halves hNF
    (naryCodeBwdL A0 (softRetX_all hWN hRG sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) (needDetMJ _))
  have hMC := monoCodeL_of_halves hMF
    (monoCodeBwdL A0 (softRetX_all hWN hRG sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) (needDetMJ _))
  gapGXL B A0 hd0 hpm hls hlf hmf hhe hrf hW hWN hRG hNC hMC
    (pokeKeepsStatic A0 hrf hW hWN hRG _)
    (fun st r q p st' hx hp => fastKeepsQM (armsI A0 env fold frozen) rfl _ hx hp)
    (invQM_emptyN _ _ libT hot)
    (optStepGXL A0 hrf hW hWN hRG hNC hMC
      (pokeKeepsStatic A0 hrf hW hWN hRG _) (cacheOpt_static hK))

end QRetO

#check @QRetO.pokeKeepsStatic
#check @QRetO.soundOpt
#check @QRetO.gapOpt
#print axioms QRetO.pokeKeepsStatic
#print axioms QRetO.soundOpt
#print axioms QRetO.gapOpt

end Opt
end SkaModel
end Formalization
