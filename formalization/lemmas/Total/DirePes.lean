import lemmas.Total.DireSteps
import lemmas.Total.PesMidProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The `%dire` poke returns, with `PesMid` proved (track TOT, run twenty-two, task 1)

`pesMid : PesMid` (`PesMidProof.lean`) is put into `finishOpt_of_steps`, `reachI_invNS` and `direAnswersS`: of the
five statements of the steps behind the walk (`FinishMid.lean`), `BakeMid`, `PesMid` and `StraightN` are
theorems, and `CoerceMid` and `SoftMid` are the two premises left of `FinishOpt`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`FinishOpt` from the two statements left**: `+collapse-shape` with `+coerce-lazy`, and `+soft-done`. -/
theorem finishOpt_of_two (hC : CoerceMid) (hS : SoftMid) : FinishOpt := finishOpt_of_steps hC hS pesMid

/-- **Every state of the full model-level reach has `InvXN lib RGN`**, from the two statements left. -/
theorem reachI_invT (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) : InvXN lib RGN st :=
  reachI_invNS A0 hrf hsoft hW hWN hC hS pesMid hot h

/-- **A `%dire` poke at a bell with code returns from every state of the full model-level reach**, by subject
and by arguments, from the two statements left. -/
theorem direAnswersT (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) {b : Bell}
    (hb : ∃ e, Treap.get st.long.code b = some e) (m : Bool) :
    ∃ r, pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.dire b m) = some r :=
  direAnswersS A0 hrf hsoft hW hWN hC hS pesMid hot h hb m

end Formalization.SkaModel.Total
