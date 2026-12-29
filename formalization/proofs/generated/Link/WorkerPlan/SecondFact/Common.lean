import proofs.generated.Link.WorkerPlan.FirstFact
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
import proofs.Model.Ska.WorkerPlan
import proofs.Model.Ska.SofModel
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/worker-lay/$ s6/offer-fits/$ s6/need-soft/$ s6/fits-local/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WorkerPlan
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 30))) (C (A 8) x534)))) = formula0 := rfl
theorem formula2_fold : (C (A 8) x531) = formula2 := rfl
theorem formula20_fold : (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) x128)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula20 := rfl
theorem formula1_fold : (C (A 8) x539) = formula1 := rfl
theorem formula21_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x167)))))) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x96))) = formula22 := rfl
theorem formula23_fold : (C (A 8) (C (C (A 9) (C (A 22398) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x124) (C (A 0) (A 2)))))))) = formula23 := rfl
theorem formula5_fold : (C (A 8) x544) = formula5 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) x550)) = formula3 := rfl
theorem formula9_fold : (C (A 6) (C Pill.nhc636118663aa (C (C (A 6) x546) (C (C (A 0) (A 12)) (C (A 0) (A 26)))))) = formula9 := rfl
theorem formula4_fold : (C (A 6) x169) = formula4 := rfl
theorem formula14_fold : (C (A 6) x553) = formula14 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 8) (C Pill.nh3f16d75d913a Pill.comp.h8db95583458a)) (C (C (A 6) (C (C (A 6) x541) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 8) x542)))) (C (A 1) (C (A 1936287860) (A 0)))))) = formula6 := rfl
theorem formula10_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x556))) (C (A 6) (C Pill.nh79b839f36a69 Pill.nhf212d20b0681))))) = formula10 := rfl
theorem formula12_fold : (C (A 6) (C Pill.nhc636118663aa x557)) = formula12 := rfl
theorem formula7_fold : (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (C (A 0) (A 12)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) Pill.nh4f1984e58be3)) x559))))) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 1)) Pill.nh58aecfc9630f)))))) = formula8 := rfl
theorem formula11_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (C (A 0) (A 122)) (C (A 0) (A 123))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x561)))))) = formula11 := rfl
theorem formula13_fold : (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 119)) Pill.nh5965d0df588d))) = formula13 := rfl

end Gen.WorkerPlan
end Link
end Formalization
