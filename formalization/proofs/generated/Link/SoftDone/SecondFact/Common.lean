import proofs.generated.Link.SoftDone.FirstFact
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
import proofs.Link.Compile.SoftDone
import proofs.Model.Ska.SccLoopSoftFin
import proofs.Link.Molds.SoftCall

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/comp/$/soft-done/^0/$ s6/comp/$/soft-done.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftDone
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row72_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row72/».row.k x) :
    minkR lib gul t x formula72 = nommG lib gul t x «row72/».nomm :=
  (show store.env «row72/».row.f = formula72 from bell72_formula) ▸ «row72/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1))))))))))) = formula0 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 114687)))) (C (C (A 0) (A 30)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 382844) (C (A 0) (A 7)))) Pill.comp.h739c3c2c8e79)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hb95ee7f67978)))))))) = formula2 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 9) (C (A 96234) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) x71)))))) = formula1 := rfl
theorem formula41_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x736))))) = formula41 := rfl
theorem formula72_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x736))) = formula72 := rfl
theorem formula41_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula72)) = formula41 := rfl

end Gen.SoftDone
end Link
end Formalization
