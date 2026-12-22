import lemmas.Total.DireRet
import lemmas.Total.FinishWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The `%dire` poke returns, with `FinishOpt` replaced by the statements of its steps (track TOT, run twenty-two)

`direAnswersI` (`DireRet.lean`) takes `FinishOpt`.  With `finishOpt_of_steps` (`FinishWire.lean`) it takes the
three statements of the steps behind the walk that are not proved: `CoerceMid`, `SoftMid`, `PesMid`
(`FinishMid.lean`); `BakeMid` and `StraightN` are theorems.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **Every state of the full model-level reach has `InvXN lib RGN`**, from the statements of the steps. -/
theorem reachI_invNS (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) : InvXN lib RGN st :=
  reachI_invN A0 hrf hsoft hW hWN (finishOpt_of_steps hC hS hP) hot h

/-- **A `%dire` poke at a bell with code returns from every state of the full model-level reach**, by subject
and by arguments, from the statements of the steps. -/
theorem direAnswersS (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) {b : Bell}
    (hb : ∃ e, Treap.get st.long.code b = some e) (m : Bool) :
    ∃ r, pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.dire b m) = some r :=
  direAnswersI A0 hrf hsoft hW hWN (finishOpt_of_steps hC hS hP) hot h hb m

end Formalization.SkaModel.Total
