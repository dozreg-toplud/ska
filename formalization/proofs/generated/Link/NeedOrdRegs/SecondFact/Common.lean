import proofs.generated.Link.NeedOrdRegs.FirstFact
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
import proofs.Link.Restated.Shape
import proofs.Link.Restated.Enc
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/need-ord-regs/$/^0/$ s6/need-ord-regs/$ s6/uni-need-ord/$ s6/msg-need-ord/$ s6/msg-need-ord-kept/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! The equations of these `match` helpers are made here, once for the table (proofs/generated/tools/linkgen/once.txt). -/
open Lean Meta in
run_meta do
  let _ ← Match.genMatchCongrEqns ``Formalization.SkaModel.Comp.msgOrdKept.match_1

namespace Formalization
namespace Link
namespace Gen.NeedOrdRegs
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row6_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row6/».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «row6/».nomm :=
  (show store.env «row6/».row.f = formula6 from bell6_formula) ▸ «row6/».runs_nomm lib gul t hx

theorem row7_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row7/».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «row7/».nomm :=
  (show store.env «row7/».row.f = formula7 from bell7_formula) ▸ «row7/».runs_nomm lib gul t hx

theorem row8_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row8/».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «row8/».nomm :=
  (show store.env «row8/».row.f = formula8 from bell8_formula) ▸ «row8/».runs_nomm lib gul t hx

theorem row9_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row9/».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «row9/».nomm :=
  (show store.env «row9/».row.f = formula9 from bell9_formula) ▸ «row9/».runs_nomm lib gul t hx

theorem row10_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row10/».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «row10/».nomm :=
  (show store.env «row10/».row.f = formula10 from bell10_formula) ▸ «row10/».runs_nomm lib gul t hx

theorem row11_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row11/».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «row11/».nomm :=
  (show store.env «row11/».row.f = formula11 from bell11_formula) ▸ «row11/».runs_nomm lib gul t hx

theorem row12_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row12/».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «row12/».nomm :=
  (show store.env «row12/».row.f = formula12 from bell12_formula) ▸ «row12/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x406))) = formula0 := rfl
theorem formula1_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x406)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula1 := rfl
theorem formula2_fold : (C (A 6) x415) = formula2 := rfl
theorem formula9_fold : (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)) = formula9 := rfl
theorem formula10_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x407))) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2)))))))) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)) = formula12 := rfl
theorem formula3_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x418 (C (A 6) x424))))))))))) = formula3 := rfl
theorem formula8_fold : (C (A 6) (C Pill.nh83189edbb534 (C x418 (C (A 6) x424)))) = formula8 := rfl
theorem formula4_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh99d4c1afc9f8))))))))) = formula4 := rfl
theorem formula7_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh99d4c1afc9f8))))))) = formula7 := rfl
theorem formula5_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x29))) = formula5 := rfl
theorem formula1_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula0) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula1 := rfl
theorem formula3_fold_nested : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula8))))))) = formula3 := rfl
theorem formula4_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula7)) = formula4 := rfl

end Gen.NeedOrdRegs
end Link
end Formalization
