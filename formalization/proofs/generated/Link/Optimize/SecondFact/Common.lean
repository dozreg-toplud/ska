import proofs.generated.Link.Optimize.FirstFact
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
import proofs.Link.Optimizer.OptOnce
import proofs.Link.Molds.Straight

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s5/optimize/$/^0/$ s5/optimize/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Optimize
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x25))) = formula0 := rfl
theorem formula2_fold : (C (A 8) x8) = formula2 := rfl
theorem formula1_fold : (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x25)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (C (A 0) (A 1)))) (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 9) (C (A 182) (C (A 0) (A 7)))) Pill.comp.h33e37faac32a))) (C (A 0) (A 6)))))) = formula1 := rfl
theorem formula3_fold : (C (A 8) x15) = formula3 := rfl
theorem formula1_fold_nested : (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 1) formula0) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (C (A 0) (A 1)))) (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 9) (C (A 182) (C (A 0) (A 7)))) Pill.comp.h33e37faac32a))) (C (A 0) (A 6)))))) = formula1 := rfl

end Gen.Optimize
end Link
end Formalization
