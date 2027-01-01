import proofs.Sound.Optimizer.GapOpt
import proofs.Sound.Compile.FwdCode

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The top without the two code premises

The theorems of `proofs/Sound/Optimizer/GapOpt.lean` take the forward halves of the code
premises as binders: `hNF : NaryCodeFwdL ..`, `hMF : MonoCodeFwdL ..`.  They are theorems at the pokes of the instance
(`naryCodeFwdL`, `monoCodeFwdL`, `proofs/Sound/Compile/FwdCode.lean`), from the walk premises the top already has.
Here the top is applied to them:

* **`soundOptC`**: `Sound` of the instance, the binder list of `soundOpt` less the two.

Nothing else is proved here; the file is the check that the two binders are discharged by the theorems as they
are stated.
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

/-- **`Sound` of the instance at `InvGL` and `StaticX`, without the code premises and without a premise on the
tables of shapes**: `soundOpt` at `naryCodeFwdL`, `monoCodeFwdL` and at the laws of the two tables of the instance
(`tabLawsI`, `proofs/Sound/Compile/FinSoundJoint.lean`).  The tables are `Total.retsSt` (the reader of
`rets.cache`) and `Total.shapeSt` (the shape of every bell with code). -/
theorem soundOptC (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool}
    (hW : WalkPre) (hWN : WalkPreN) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧
        StaticX st) :=
  have hT := tabLawsI (M := M) (H := H) A0 (env := env) (fold := fold) (frozen := frozen)
    (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre)
  soundOpt A0 hW hWN hT
    (naryCodeFwdL A0 (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) hT.cover)
    (monoCodeFwdL A0 (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) hT.cover)

end QRetO
end Opt
end SkaModel
end Formalization
