import proofs.generated.Link.RemoveDeadCode.FirstFact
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
import proofs.Model.Ska.Opt
import proofs.Link.Molds.Op
import proofs.Link.Optimizer.OptDead
import proofs.Link.Restated.DeadSet
import proofs.Link.Molds.Jmp
import proofs.Link.Hoon.TreapMap

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s7/jmp-regs/$ s7/get-regs/$ s5/remove-dead-code/$/^0/$/^0/$ s5/remove-dead-code/$/^0/$ s5/remove-dead-code/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveDeadCode
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2)))))))) = formula0 := rfl
theorem formula1_fold : (C (A 6) x489) = formula1 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 8) x499)))) = formula2 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x501) (C (A 7) x502)))))))) = formula3 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x501) (C (A 7) x502))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula4 := rfl
theorem formula4_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula3) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula4 := rfl

end Gen.RemoveDeadCode
end Link
end Formalization
