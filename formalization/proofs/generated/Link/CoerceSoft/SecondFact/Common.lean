import proofs.generated.Link.CoerceSoft.FirstFact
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
import proofs.Model.Ska.CompModel
import proofs.Link.Support.OnceNeedHasNone
import proofs.Link.Run.SoftWalk
import proofs.Link.Molds.PoleList
import proofs.Model.Ska.CompDirectM
import proofs.Link.Molds.NextResolved
import proofs.Model.Ska.CoerceSoftArm
import proofs.Link.Compile.CoerceGate
import proofs.Link.Support.CacheForm
import proofs.Link.Molds.Soft
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-has-none/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/coerce-soft/$/^0/$ s6/comp/$/coerce-soft/$/^1/$@first-request s6/comp/$/coerce-soft/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! The equations of these `match` helpers are made here, once for the table (proofs/generated/tools/linkgen/once.txt). -/
open Lean Meta in
run_meta do
  let _ ← Match.genMatchCongrEqns ``Formalization.SkaModel.Comp.coerceSoftW.match_1
  let _ ← Match.genMatchCongrEqns ``Formalization.SkaModel.Comp.coerceSoftW.match_6

namespace Formalization
namespace Link
namespace Gen.CoerceSoft
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : Pill.comp.emir.battery = formula0 := rfl
theorem formula1_fold : Pill.comp.emit.battery = formula1 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x532)))) = formula2 := rfl
theorem formula3_fold : (C (A 8) Pill.comp.h6131cf597782) = formula3 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) Pill.comp.h6131cf597782)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula4 := rfl
theorem formula5_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x544))))))) = formula5 := rfl
theorem formula6_fold : (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x545 (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula6 := rfl
theorem formula7_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 120)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) Pill.comp.h7c979f3a0020)))) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 8190))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x546)))))) = formula8 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x554))))) = formula9 := rfl
theorem formula4_fold_nested : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) formula3) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula4 := rfl

end Gen.CoerceSoft
end Link
end Formalization
