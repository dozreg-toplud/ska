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
import proofs.Link.Optimizer.TrimLink
import proofs.Link.Restated.TrimT
import proofs.Link.Molds.Jmp
import proofs.Link.Hoon.TreapMap

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s5/trim-trace-hints/$/^0/$/^0/$ s5/trim-trace-hints/$/^0/$/^1/$/^0/$ s5/trim-trace-hints/$/^0/$/^1/$ s5/trim-trace-hints/$/^0/$/^2/$/^0/$ s5/trim-trace-hints/$/^0/$/^2/$ s5/trim-trace-hints/$/^0/$ s5/trim-trace-hints/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.TrimTraceHints
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row9_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row9/».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «row9/».nomm :=
  (show store.env «row9/».row.f = formula9 from bell9_formula) ▸ «row9/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 8) (C x153 Pill.comp.hbc3df32630ef)) = formula0 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula9 := rfl
theorem formula1_fold : (C (A 8) x171) = formula1 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (C (A 0) (A 508)) (C (A 0) (A 509))))) (C (A 8) (C (C (C (A 0) (A 252)) (C (A 0) (A 12))) (C (A 6) x567)))))) = formula2 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x569)) = formula3 := rfl
theorem formula4_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 2046))) (C (A 10) (C (C (A 14) (C (C (A 0) (A 2044)) (C (A 0) (A 2045)))) (C (A 10) (C (C (A 6) (C (A 0) (A 1021))) (C (A 0) (A 127)))))))))) x572))) = formula4 := rfl
theorem formula7_fold : (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 8) x36) (C (A 8) x37)))) = formula7 := rfl
theorem formula5_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 4) (C (A 0) (A 12))) (C (A 0) (A 27)))) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6) x33) (C (C (A 0) (A 2)) (C (C (A 0) (A 58)) (C (A 0) (A 2))))))))))) = formula5 := rfl
theorem formula6_fold : (C (A 6) x35) = formula6 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 1) (C (A 6) x259)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula17 := rfl
theorem formula8_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x38))) = formula8 := rfl

end Gen.TrimTraceHints
end Link
end Formalization
