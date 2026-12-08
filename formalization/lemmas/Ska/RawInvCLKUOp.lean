import lemmas.Ska.RawInvCLKURunCases
import lemmas.Ska.OptTrimBr

/-!
# The run calculus at the trace bracket's op class (track C10, HT2 7.1 (i))

The calculus' op class `Op` (`NCRh`, `BlobOk`, `KUBinI`, `KUStepsG`, `KUStepsGS`; default `none`, the old forms)
lets a family about block contents follow only the steps whose ops it admits.  The trace bracket of `RunBrH`
(`OptTrimBr.lean`) runs at `Op := some NoFrame`: every op without a trace hint leaves every stack as it is.

* **`opBase_noFrame`**: the instance `OpBase Hh (some NoFrame)`: every op with no trace hint (`trOp`) has no
  frame.  So every case lemma of the calculus (`kur_consG`, `kur_n3G` to `kur_n12G`, the soft calls and blocks,
  `kur_n11sG` whose `%hsp` / `%hse` have no frame) holds at the bracket's class: their blocks (the emits of `%3`,
  `%4`, `%5`, `%6`, `%12`, the call blocks of `callLM` / `kurs_callLS`, `doneBlocks`) carry only such ops, and the
  neutral steps they take (`ncrh_re`, `ncrh_setTag`, `ncrh_doneBlocks`, `ncrh_needOrdAllocRegs`, ...) are `NCRh`
  at every class with `OpBase`.
* **`noFrame_of_trOp`**: the fact itself (`noFrame_safe` is its instance at the `safeAssign` ops).

The steps a family proves itself (`+kern`'s `kernNeed` ops, `+collapse-lazy-atom`'s and `+mede`'s ops, the
fields `kerf`, `collapse`, `mede`) emit only `%mov`, `%imm`, `%con`, `%hed`, `%tal` and crash tests, all with
`trOp = false`, so `noFrame_of_trOp` gives their ops `NoFrame`; a `KeepSt (OpsIn P)` lemma for each of them is
the next step (C10 report, section 3).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Comp Lazy Opt

/-- **An op with no trace hint has no frame** (track C10). -/
theorem noFrame_of_trOp {op : Pole} (h : trOp op = false) : NoFrame op := by
  intro g; cases op <;> simp_all [trOp, brOp, traceKey]

/-- **The trace bracket's class holds the run's plain ops** (track C10): the instance `OpBase Hh (some NoFrame)`. -/
instance opBase_noFrame {Hh : Bool} : OpBase Hh (some NoFrame) := ⟨fun _ h => noFrame_of_trOp h⟩

/-- `noFrame_safe` is an instance of `noFrame_of_trOp` (the ops `safeAssign` takes have no trace hint). -/
example {op : Pole} (h : trOp op = false) : OpR true (some NoFrame) op := OpBase.base op h

end Raw
end SkaModel
end Formalization

open Formalization SkaModel Raw in
#check @noFrame_of_trOp
open Formalization SkaModel Raw in
#check @opBase_noFrame
open Formalization SkaModel Raw in
#check @HintOk.blob
open Formalization SkaModel Raw in
#check @KUStepsG.epilI
open Formalization SkaModel Raw in
#check @KUStepsG.prolI
open Formalization SkaModel Raw in
#check @KUStepsGS.prolBondK
open Formalization SkaModel Raw in
#check @kur_n11dG
open Formalization SkaModel Raw in
#print axioms noFrame_of_trOp
open Formalization SkaModel Raw in
#print axioms opBase_noFrame
open Formalization SkaModel Raw in
#print axioms KUStepsGS.prolBondK
open Formalization SkaModel Raw in
#print axioms kur_n11dG
