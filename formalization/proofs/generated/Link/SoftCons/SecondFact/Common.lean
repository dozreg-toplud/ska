import proofs.generated.Link.SoftCons.FirstFact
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

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/need-to-ordered/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftCons
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row10_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row10/».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «row10/».nomm :=
  (show store.env «row10/».row.f = formula10 from bell10_formula) ▸ «row10/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x121))))) = formula0 := rfl
theorem formula10_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x121))) = formula10 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x523)))) = formula1 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 24))) (C (C (A 6) x110) (C (A 1) (A 1)))))))) = formula2 := rfl
theorem formula3_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x525))))))))) = formula3 := rfl
theorem formula6_fold : (C (A 8) Pill.comp.h6131cf597782) = formula6 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) Pill.comp.h6131cf597782)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula7 := rfl
theorem formula0_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula10)) = formula0 := rfl
theorem formula7_fold_nested : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) formula6) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula7 := rfl

end Gen.SoftCons
end Link
end Formalization
