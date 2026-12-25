import proofs.generated.Link.NeedFits.FirstFact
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
import proofs.Model.Ska.BakeNeed
import proofs.Link.Compile.BakeNeedBinder
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/need-fits/$ s6/need-fits/$@need-ordered s6/bake-need-ord/$/^0/$ s6/bake-need-ord/$ s6/bake-need/$/^0/$/^0/$ s6/bake-need/$/^0/$ s6/bake-need/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.NeedFits
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 6) x431) = formula0 := rfl
theorem formula1_fold : (C (A 6) x435) = formula1 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) x435)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula2 := rfl
theorem formula3_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 1016)))) x438)))) = formula3 := rfl
theorem formula4_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) x439)) x445)))) = formula4 := rfl
theorem formula5_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) x439)) x445))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula5 := rfl
theorem formula2_fold_nested : (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) formula1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula2 := rfl
theorem formula5_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) formula4) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula5 := rfl

end Gen.NeedFits
end Link
end Formalization
