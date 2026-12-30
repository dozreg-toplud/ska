import proofs.generated.Link.TrimInputs.FirstFact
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
import proofs.Model.Ska.InputMask
import proofs.Link.Library.SetOps
import proofs.Model.Ska.CutInput
import proofs.Link.Hoon.TreapMap

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s5/kept-by/$ s5/cut-input/$/^0/$ s5/cut-input/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.TrimInputs
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 120)))) x493))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula0 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 120)))) x493)) = formula1 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 8) x494) (C (A 0) (A 0)))))))) = formula2 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) (C (A 8) x14)) (C (A 0) (A 1))))) (C (A 8) x21))) = formula3 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 6) (C (C (A 0) (A 1019)) x18)) (C (A 8) x20)))) = formula6 := rfl
theorem formula18_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x42)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula18 := rfl
theorem formula4_fold : (C (A 8) x14) = formula4 := rfl
theorem formula8_fold : (C (A 8) x19) = formula8 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 750) (C (A 0) (A 65535)))) Pill.comp.hfccb6ab58cc1)) (C (A 6) x498)))))))) = formula9 := rfl
theorem formula21_fold : (C (A 6) x157) = formula21 := rfl
theorem formula7_fold : (C (A 6) x15) = formula7 := rfl
theorem formula10_fold : (C (A 8) (C (C (A 9) (C (A 1564410) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x38) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) = formula10 := rfl
theorem formula24_fold : (C (A 8) x239) = formula24 := rfl
theorem formula11_fold : (C (A 8) x37) = formula11 := rfl
theorem formula0_fold_nested : (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (A 8) (C (C (A 1) formula1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula0 := rfl
theorem formula3_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) formula4) (C (A 0) (A 1))))) (C (A 8) x21))) = formula3 := rfl

end Gen.TrimInputs
end Link
end Formalization
