import lemmas.Opt.GapOpt
import lemmas.Bwd.BwdFwdCode

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The top without the two code premises (track BWD, run eight)

`QRetO.gapOpt` and `QRetO.soundOpt` (`lemmas/Opt/GapOpt.lean`, track OPT) take the forward halves of the code
premises as binders: `hNF : NaryCodeFwdL ..`, `hMF : MonoCodeFwdL ..`.  They are theorems at the pokes of the
instance (`naryCodeFwdL`, `monoCodeFwdL`, `BwdFwdCode.lean`), from the walk premises the top already has.  Here
the top is applied to them:

* **`gapOptC`**: `Assembly.Gap` of the instance, the binder list of `gapOpt` less `hNF` and `hMF`.
* **`soundOptC`**: `Sound` of the instance, the binder list of `soundOpt` less the two.

Nothing else is proved here; the file is the check that the two binders are discharged by the theorems as they
are stated.  (The owner of `GapOpt.lean` may take the two lines there and delete this file.)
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

/-- **`Sound` of the instance at `InvGL` and `StaticX`, without the code premises**: `soundOpt` at
`naryCodeFwdL`, `monoCodeFwdL`. -/
theorem soundOptC (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hW : WalkPre) (hWN : WalkPreN) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧
        StaticX st) :=
  soundOpt A0 hrf hW hWN
    (naryCodeFwdL A0 (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre))
    (monoCodeFwdL A0 (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre))

/-- **`Assembly.Gap` of the instance at `InvGL` and `StaticX`, without the code premises**: `gapOpt` at
`naryCodeFwdL`, `monoCodeFwdL`.  What is left of the list: the bridge and the library facts of the assembly, the
two rest forms of the walk premises.  (`KeepsCache` is no binder since run six of track OPT: the theorem
`keepsCache`, `lemmas/Opt/GuardDriver.lean`, read inside `gapOpt`.  `RetGapS3` is no binder since run twenty-three
of track FIN: deleted, the soft return is `softRetX_all` from `WalkPreN` alone.)

Superseded by `FrBridge` (2026-12-23): `hpm` was false at every `StBridge`, see track ST. -/
theorem gapOptC (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (fun st => InvGL (M := M) (H := H) libT
        (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ StaticX st)) :=
  gapOpt B A0 hd0 hpm hls hlf hmf hhe hrf hW hWN
    (naryCodeFwdL A0 (softRetX_all (Total.walkPreN_of_rest hWN) sccFuelX) (Total.walkPre_of_rest hW)
      (Total.walkPreN_of_rest hWN) (finishOpt_of_softPre RunSpec.softPre))
    (monoCodeFwdL A0 (softRetX_all (Total.walkPreN_of_rest hWN) sccFuelX) (Total.walkPre_of_rest hW)
      (Total.walkPreN_of_rest hWN) (finishOpt_of_softPre RunSpec.softPre))

end QRetO
end Opt
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Opt.QRetO.soundOptC
#print axioms Formalization.SkaModel.Opt.QRetO.gapOptC
