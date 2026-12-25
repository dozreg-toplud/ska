import proofs.generated.Link.Alias.FirstFact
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
import proofs.Link.Restated.PoleBunt
import proofs.Link.Restated.AliasT
import proofs.Link.Restated.AliasLink
import proofs.Link.Restated.AliasJoinLink
import proofs.Link.Restated.AliasJoin
import proofs.Link.Restated.AliasWalkLink
import proofs.Link.Restated.TopoSet
import proofs.Link.Restated.JabLink
import proofs.Link.Restated.AliasBlockLink
import proofs.Link.Molds.Op
import proofs.Link.Restated.AliasGateLink
import proofs.Link.Molds.Jmp
import proofs.Link.Hoon.TreapMap

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s7/jmp/$ s7/pole/$ s5/alias/$/^0/rn/$ s5/alias/$/^0/join-reg/$ s5/alias/$/^0/param-info/$/^0/$ s5/alias/$/^0/param-info/$ s5/alias/$/^0/join-info/$/^0/$ s5/alias/$/^0/join-info/$ s5/alias/$/^0/join-imms/$/^0/$ s5/alias/$/^0/join-imms/$ s5/alias/$/^0/$/^0/$ s5/alias/$/^0/$/^1/$ s5/alias/$/^0/$/^2/$ s5/alias/$/^0/$/^9/$ s5/alias/$/^0/$/^10/$ s5/alias/$/^0/$/^11/$/^0/$ s5/alias/$/^0/$/^11/$ s5/alias/$/^0/$/^12/$/^3/$ s5/alias/$/^0/$/^12/$/^4/$ s5/alias/$/^0/$/^12/$ s5/alias/$/^0/$ s5/alias/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Alias
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row22_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row22/».row.k x) :
    minkR lib gul t x formula22 = nommG lib gul t x «row22/».nomm :=
  (show store.env «row22/».row.f = formula22 from bell22_formula) ▸ «row22/».runs_nomm lib gul t hx

theorem row31_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row31/».row.k x) :
    minkR lib gul t x formula31 = nommG lib gul t x «row31/».nomm :=
  (show store.env «row31/».row.f = formula31 from bell31_formula) ▸ «row31/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 8) (C x488 Pill.comp.hbc3df32630ef)) = formula0 := rfl
theorem formula31_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula31 := rfl
theorem formula1_fold : (C (A 8) x490) = formula1 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) = formula2 := rfl
theorem formula3_fold : x495 = formula3 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 63)))) Pill.nh1435e945cb2f)) = formula4 := rfl
theorem formula5_fold : (C (A 8) x498) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 29)))) (C (C (A 1) (A 0)) (C (A 6) x500)))) = formula6 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 29)))) (C (C (A 1) (A 0)) (C (A 6) x500))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 29)))) (C (C (A 1) (A 0)) (C (A 6) x503)))) = formula8 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 29)))) (C (C (A 1) (A 0)) (C (A 6) x503))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula9 := rfl
theorem formula10_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 16777215)))) Pill.nhfde2640d66ab)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 8174)))) (C (A 0) (A 2)))))))) = formula10 := rfl
theorem formula11_fold : (C (A 6) x504) = formula11 := rfl
theorem formula12_fold : (C (A 8) x505) = formula12 := rfl
theorem formula13_fold : (C (A 8) x506) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x511) (C (A 0) (A 2)))))))) = formula14 := rfl
theorem formula15_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) x512) Pill.comp.hfe5621f2f444)))))) (C (A 0) (A 0))))) = formula15 := rfl
theorem formula16_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x516)) = formula16 := rfl
theorem formula17_fold : (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 137438953471)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) Pill.comp.hde8f0ee2c325))) (C (A 0) (A 6)))) = formula17 := rfl
theorem formula18_fold : (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 137438953471)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) Pill.comp.hde8f0ee2c325))) (C (A 0) (A 6)))) = formula18 := rfl
theorem formula19_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 6) x522))) = formula19 := rfl
theorem formula55_fold : (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 134217727)))) (C (A 9) x8))) = formula55 := rfl
theorem formula20_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 247)))) (C (C (C (A 0) (A 895)) (C (A 0) (A 12))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) x523) (C (A 6) x527)))))))) = formula20 := rfl
theorem formula22_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula22 := rfl
theorem formula21_fold : (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 1))))))))) (C (A 7) Pill.nhbdcf8f5cf723))) = formula21 := rfl
theorem formula33_fold : (C (A 8) (C (C (A 7) (C (C (A 0) (A 13)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 1) (C (A 8) (C (C (A 0) (A 60)) Pill.comp.hc5808a113229))) (C (A 0) (A 1))))) = formula33 := rfl
theorem formula7_fold_nested : (C (A 8) (C (C (A 1) formula6) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula7 := rfl
theorem formula9_fold_nested : (C (A 8) (C (C (A 1) formula8) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula9 := rfl

end Gen.Alias
end Link
end Formalization
