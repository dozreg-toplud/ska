import lemmas.Total.GapFields
import lemmas.Total.DirePes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The `%dire` statement over a bridge (track TOT, run twenty-two, task 4: `direGapI`)

`direAnswersT` (`DirePes.lean`) is at the level of the state `CSt`.  Here it is over ANY decoding of the state
noun (`StBridge`, `pkOf`, `InvOf` of `GapFields.lean`), at the cores of the model-level reach of the assembly:

* `reachGapN`: every core that the pill's core becomes decodes to a state with `InvXN lib RGN`;
* `direGapI`: from such a core a `%dire` poke returns, if the bell has code in the code table of the state the
  core decodes to.

The premises are those of `direAnswersT` (`WalkPre`, `WalkPreN`, `CoerceMid`, `SoftMid`, `SoftRetX`), and the
bridge under which the pill's core reads as the empty state.  The side condition "the bell has code" is NOT
discharged here: it is the contract's ("the interpreter issues `%dire` only at a bell with code").
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.Pill Formalization.SkaModel Formalization.Hoon Formalization.Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.PokeM Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Raw.RawStGenCheck

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **`InvXN` holds of every core that the pill's core becomes** in the model-level reach of the assembly, with
`pk` the instance over a bridge. -/
theorem reachGapN (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid)
    {hot : H} (hd : B.dec cor = some (emptyN hot)) {cr : Noun}
    (h : ReachI lib (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) cor cr) :
    InvOf B (InvXN lib RGN) cr :=
  reachI_keeps lib (pokeKeeps_of B (pokeKeepsNI A0 hrf hsoft hW hWN (finishOpt_of_two hC hS) _))
    (invKept_of B (fun _ _ _ _ _ hI hp => fastKeepsN (armsI A0 env fold frozen) rfl _ hI hp))
    (invStart_of B hd (invXN_emptyN lib hot)) h

/-- **From every core of that reach a `%dire` poke at a bell with code returns**, by subject and by arguments. -/
theorem direGapI (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid)
    {hot : H} (hd : B.dec cor = some (emptyN hot)) {cr : Noun}
    (h : ReachI lib (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) cor cr) {b : Bell}
    (hb : ∀ st, B.dec cr = some st → ∃ e, Treap.get st.long.code b = some e) (m : Bool) :
    ∃ r, pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)) cr (Ovum.dire b m) = some r := by
  obtain ⟨st, hdec, hI⟩ := reachGapN B A0 hrf hsoft hW hWN hC hS hd h
  obtain ⟨r, hr⟩ := direAnswersN (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft)
    (memberOpt_of hWN (finishOpt_of_two hC hS)) hI (hb st hdec) m
  exact ⟨(r.1, B.enc cr r.2), by simp [pkOf, hdec, hr]⟩

end Formalization.SkaModel.Total
