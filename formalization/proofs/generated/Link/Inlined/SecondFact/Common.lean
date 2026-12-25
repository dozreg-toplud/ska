import proofs.generated.Link.Inlined.FirstFact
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
import proofs.Total.Inlined
import proofs.Link.Support.Once
import proofs.Model.Ska.FolLoop
import proofs.Link.Compile.Callee
import proofs.Link.Compile.Inlined
import proofs.Link.Compile.InlinedN
import proofs.Link.Support.SecondFactTest
import proofs.Link.Molds.Nomm
import proofs.Link.Molds.Bell
import proofs.Link.Hoon.TreapKey
import proofs.Link.State.Molds

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/nomm-size/$/^0/$ s6/nomm-size/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/scc-of/$@hit s6/inlined/$/^0/$ s6/inlined/$/^1/$ s6/inlined/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inlined
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 6) x493) = formula0 := rfl
theorem formula1_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x493)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula1 := rfl
theorem formula2_fold : Pill.safe_nomm.battery = formula2 := rfl
theorem formula3_fold : Pill.safe_fol_fol.battery = formula3 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x497) (C (C (A 0) (A 5)) (C (A 0) (A 59)))))))) = formula4 := rfl
theorem formula10_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x114))))) = formula10 := rfl
theorem formula11_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x472)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31)))))))) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x193 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula12 := rfl
theorem formula5_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x103) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2))))) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C Pill.nh973050ddd303 Pill.nhd002da741a07)) = formula6 := rfl
theorem formula7_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x106)))))) = formula7 := rfl
theorem formula1_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula0) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula1 := rfl

end Gen.Inlined
end Link
end Formalization
