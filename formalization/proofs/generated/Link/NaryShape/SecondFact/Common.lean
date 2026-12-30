import proofs.generated.Link.NaryShape.FirstFact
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
import proofs.Model.Ska.InputLay
import proofs.Model.Ska.SofModel
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/shape-to-lay/$ s6/lay-fits/$ s6/need-soft/$ s6/lay-fits-local/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.NaryShape
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 30))) (C (A 8) x511)))) = formula0 := rfl
theorem formula2_fold : (C (A 8) x508) = formula2 := rfl
theorem formula20_fold : (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) x106)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula20 := rfl
theorem formula1_fold : (C (A 8) x516) = formula1 := rfl
theorem formula21_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x146)))))) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x73))) = formula22 := rfl
theorem formula23_fold : (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x101) (C (A 0) (A 2)))))))) = formula23 := rfl
theorem formula5_fold : (C (A 8) x521) = formula5 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) x527)) = formula3 := rfl
theorem formula9_fold : (C (A 6) (C Pill.nhc636118663aa (C (C (A 6) x523) (C (C (A 0) (A 12)) (C (A 0) (A 26)))))) = formula9 := rfl
theorem formula4_fold : (C (A 6) x129) = formula4 := rfl
theorem formula14_fold : (C (A 6) x530) = formula14 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 8) (C Pill.nh3f16d75d913a Pill.comp.h8db95583458a)) (C (C (A 6) (C (C (A 6) x518) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 8) x519)))) (C (A 1) (C (A 1936287860) (A 0)))))) = formula6 := rfl
theorem formula12_fold : (C (A 6) (C Pill.nhc636118663aa x539)) = formula12 := rfl
theorem formula7_fold : (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (C (A 0) (A 12)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) Pill.nh4f1984e58be3)) x542))))) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 1)) Pill.nh58aecfc9630f)))))) = formula8 := rfl
theorem formula11_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (C (A 0) (A 122)) (C (A 0) (A 246))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x535)))))) = formula11 := rfl
theorem formula27_fold : (C (A 6) (C Pill.comp.h6e35092b047e (C (C (A 6) (C x3 (C (C (A 0) (A 1014)) (C (A 8) (C (C (A 9) (C (A 11198) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (A 0) (A 2038)))) (C (A 0) (A 2))))))))))) (C (A 8) x4)))) = formula27 := rfl
theorem formula13_fold : (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 119)) Pill.nh5965d0df588d))) = formula13 := rfl

end Gen.NaryShape
end Link
end Formalization
