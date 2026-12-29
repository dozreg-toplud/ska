import proofs.generated.Link.WorkerCons.FirstFact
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
import proofs.Link.Support.OnceNeedHasNone
import proofs.Link.Run.SoftWalk
import proofs.Link.Molds.Soft
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/comp/$/need-has-none/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WorkerCons
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x485)))) = formula0 := rfl
theorem formula1_fold : Pill.comp.h12c0e137f152 = formula1 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) Pill.comp.h12c0e137f152) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula2 := rfl
theorem formula2_fold_nested : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) formula1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula2 := rfl

end Gen.WorkerCons
end Link
end Formalization
