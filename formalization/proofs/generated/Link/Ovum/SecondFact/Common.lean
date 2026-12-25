import proofs.generated.Link.Ovum.FirstFact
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
import proofs.Link.Molds.Ovum

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s4/validate-ovum/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ovum
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 8) (C (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 0) (A 0)) (C (A 6) x3)))) Pill.comp.hbc3df32630ef)) = formula0 := rfl
theorem formula1_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1819047270)) (C (A 0) (A 12)))) (C (C Pill.nh75570e3b7b16 (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 0) (A 55))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1937007978)) (C (A 0) (A 12)))) x11))))) Pill.comp.hbc3df32630ef)) = formula1 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 6) (C Pill.nh4c108981eb0c (C (C (C (C (A 8) (C (C (A 9) (C (A 84) (C (A 0) (A 7)))) Pill.comp.hdefe7ce3038e)) (C (A 0) (A 25))) (C (A 0) (A 13))) (C (A 0) (A 0))))) Pill.comp.hbc3df32630ef)) = formula2 := rfl

end Gen.Ovum
end Link
end Formalization
