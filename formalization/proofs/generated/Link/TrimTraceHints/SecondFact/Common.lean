import proofs.generated.Link.TrimTraceHints.FirstFact
import proofs.Link.Support.SecondFactBase
import proofs.Link.Support.Molds
import proofs.Link.Support.MoldsGen
import proofs.Link.Support.StdLib
import proofs.Link.Support.SecondFactFold
import proofs.Link.Library.All
import proofs.Link.Support.ModelAux
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.ShapeCollapse
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CoerceSoft
import proofs.Model.Ska.CoerceLazy
import proofs.Link.Analysis.Axes
import proofs.Link.Hoon.Layer1
import proofs.Sound.Analysis.Sock
import proofs.Link.Restated.PoleBunt
import proofs.Link.Optimizer.TrimOps
import proofs.Link.Restated.TrimT
import proofs.Link.Optimizer.TrimLink
import proofs.Link.Optimizer.TrimBells
import proofs.Link.Optimizer.TrimTrace
import proofs.Link.Optimizer.TrimRule
import proofs.Link.Optimizer.TrimGate
import proofs.Link.Molds.TrimKey
import proofs.Link.Molds.Op
import proofs.Link.Molds.Jmp
import proofs.Link.Hoon.TreapMap

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s7/pole/$ s5/trim-trace-hints/$/^3/$ s5/trim-trace-hints/$/^2/$/^0/$ s5/trim-trace-hints/$/^2/$ s5/trim-trace-hints/$/^5/$/^0/$ s5/trim-trace-hints/$/^5/$ s5/trim-trace-hints/$/^4/$/^0/$ s5/trim-trace-hints/$/^4/$/^1/$ s5/trim-trace-hints/$/^4/$ s5/trim-trace-hints/$/^1/$/^1/$/^0/$ s5/trim-trace-hints/$/^1/$/^0/$ s5/trim-trace-hints/$/^1/$/^1/$ s5/trim-trace-hints/$/^1/$/^2/$ s5/trim-trace-hints/$/^1/$/^3/$ s5/trim-trace-hints/$/^1/$ s5/trim-trace-hints/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! The equations of these `match` helpers are made here, once for the table (proofs/generated/tools/linkgen/once.txt). -/
open Lean Meta in
run_meta do
  let _ ← Match.genMatchCongrEqns ``Formalization.Link.openedOpT.match_1

namespace Formalization
namespace Link
namespace Gen.TrimTraceHints
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row17_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row17/».row.k x) :
    minkR lib gul t x formula17 = nommG lib gul t x «row17/».nomm :=
  (show store.env «row17/».row.f = formula17 from bell17_formula) ▸ «row17/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 8) (C x146 Pill.comp.hbc3df32630ef)) = formula0 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula17 := rfl
theorem formula1_fold : (C (A 8) x498) = formula1 := rfl
theorem formula2_fold : (C (A 6) x43) = formula2 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 8) (C (C (A 0) (A 126)) Pill.comp.h9ec1dc9ce37c)) x40)) = formula3 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) x41))))) = formula4 := rfl
theorem formula5_fold : (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 254)) Pill.nh65c492622572))))))) = formula5 := rfl
theorem formula6_fold : (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 200245087) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x499) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) = formula6 := rfl
theorem formula7_fold : (C (A 6) x503) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 2042) (C (A 0) (A 131061))) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 63)))))))) (C (A 8) x505)))) = formula8 := rfl
theorem formula9_fold : (C (A 6) x509) = formula9 := rfl
theorem formula10_fold : (C (A 8) (C (C (A 9) (C (A 598) (C (A 0) (A 536870911)))) Pill.nh1545b036b4c0)) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 253))) (C (A 0) (A 2)))))))) Pill.nh1623529c1fd0)) = formula11 := rfl
theorem formula12_fold : (C (A 8) x513) = formula12 := rfl
theorem formula27_fold : (C (A 8) x242) = formula27 := rfl
theorem formula13_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1702194275)) (C (A 0) (A 12)))) x514)) Pill.comp.hbc3df32630ef)) = formula13 := rfl
theorem formula14_fold : (C (A 6) (C Pill.comp.ha5658211f050 Pill.nh8cf3a1c2de17)) = formula14 := rfl
theorem formula15_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 250)))) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C Pill.nhc0dff7d8e9b7 Pill.nh2df1222b8a79)) (C (A 8) Pill.nh2af545f01982)))))) = formula15 := rfl
theorem formula16_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) Pill.nh397dab186dbb)) (C (A 1) (A 1))))) x39))) (C (A 0) (A 1))))) x45)))) = formula16 := rfl

end Gen.TrimTraceHints
end Link
end Formalization
