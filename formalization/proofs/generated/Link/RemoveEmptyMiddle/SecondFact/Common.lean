import proofs.generated.Link.RemoveEmptyMiddle.FirstFact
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
import proofs.Link.Optimizer.Middle
import proofs.Link.Restated.MiddleLink
import proofs.Link.Restated.MiddleJug
import proofs.Sound.Optimizer.OptMiddle
import proofs.Model.Ska.Opt
import proofs.Link.Molds.Op
import proofs.Link.Restated.ReadersLink
import proofs.Link.Restated.AliasLink
import proofs.Link.Hoon.TreapMap
import proofs.Link.Molds.Jmp

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s7/pole/$@mid s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$ s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$ s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$ s5/remove-empty-middle/$/^2/rewrite-hop/$ s5/remove-empty-middle/$/^2/rewrite-jump/$ s5/remove-empty-middle/$/^2/$/^0/$ s5/remove-empty-middle/$/^2/$ s7/jmp-regs/$ s7/get-regs/$ s5/remove-empty-middle/$/^1/$/^0/$ s5/remove-empty-middle/$/^1/$/^1/$ s5/remove-empty-middle/$/^1/$ s5/remove-empty-middle/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveEmptyMiddle
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row15_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row15/».row.k x) :
    minkR lib gul t x formula15 = nommG lib gul t x «row15/».nomm :=
  (show store.env «row15/».row.f = formula15 from bell15_formula) ▸ «row15/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 8) (C x141 Pill.comp.hbc3df32630ef)) = formula0 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula15 := rfl
theorem formula1_fold : (C (A 8) x480) = formula1 := rfl
theorem formula2_fold : (C (A 5) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) x481) Pill.nh5d8e6b44002c)))) = formula2 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 0) (A 0))))) (C (A 6) x482)))) = formula3 := rfl
theorem formula4_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 134217727)))) Pill.nh88c2a465c4d3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))))) = formula4 := rfl
theorem formula5_fold : (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 10)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 22)))) (C (C (A 6) (C (C (A 8) x483) (C (C (A 8) x486) (C (A 0) (A 14))))) (C (A 0) (A 14))))) (C (A 0) (A 14))))))) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x487) (C (A 0) (A 0))))))) (C (A 0) (A 6))))) = formula6 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 6) x490) x491)) = formula7 := rfl
theorem formula8_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nh82b9f7fc145d)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.nhc21f965a4520 (C (C (A 1) (C (A 8) (C (C (A 6) x490) x491))) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))) = formula8 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2)))))))) = formula9 := rfl
theorem formula10_fold : (C (A 6) x504) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) Pill.nh1647c3f5e908)) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 340) (C (A 0) (A 1023)))) Pill.comp.h9ec1dc9ce37c)))) Pill.nh335f16895584)) (C (A 0) (A 2)))))))) = formula12 := rfl
theorem formula13_fold : (C (A 8) x507) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 6) x509) (C (A 8) (C (C (A 1) Pill.nhf6f9711e7401) (C (A 9) (C (A 10) (C (A 0) (A 1)))))))) = formula14 := rfl
theorem formula8_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nh82b9f7fc145d)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.nhc21f965a4520 (C (C (A 1) formula7) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))) = formula8 := rfl

end Gen.RemoveEmptyMiddle
end Link
end Formalization
