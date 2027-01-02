import proofs.generated.Link.Ev.FirstFact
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
import proofs.Sound.Analysis.EvModel
import proofs.Link.Analysis.Pi
import proofs.Link.Analysis.EvArms
import proofs.Link.Analysis.EvState
import proofs.Sound.Analysis.Analysis
import proofs.Model.Spec
import proofs.Sound.Analysis.FolLoop
import proofs.Sound.Analysis.Pi
import proofs.Link.Analysis.EvRegs
import proofs.Sound.Interpreter.Types
import proofs.Model.Ska.Sock
import proofs.Link.Analysis.EvGo
import proofs.Link.Molds.Sock
import proofs.Link.Molds.RegsTyped
import proofs.Link.Library.LookSet

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s8/ev/last/$ s8/ev/bat/$ s8/ev/built/$/^0/$ s8/ev/built/$ s8/ev/get/$ s8/ev/has/$/^0/$ s8/ev/has/$ s8/ev/slot/$/^0/$ s8/ev/slot/$ s8/ev/shape/$ s8/ev/wide/$/^0/$ s8/ev/wide/$ s8/ev/edit/$/^0/$ s8/ev/edit/$ s8/chain-cape/$/^0/$/^0/$ s8/chain-cape/$/^0/$ s8/chain-cape/$ s8/ev/code/$/^0/$ s8/ev/code/$@pass s8/ev/code/$ s8/ev/real/$ s8/ev/flag/$ s8/ev/cell/$ s8/ev/firm/$/^0/$ s8/ev/firm/$ s8/ev/pure/$ s8/ev/jet/$/^0/$ s8/ev/jet/$/^1/$ s8/ev/jet/$ s8/ev/peak/$ s8/ev/sock-of/$ s8/ev/spring-of/$ s8/ev-bat/$@core s8/ev/go/$@11s s8/ev/go/$@11d s8/ev/go/$@11f s8/ev/go/$@11x s8/ev/go/$@11y s8/ev/go/$@atom s8/ev/go/$@cons s8/ev/go/$@0 s8/ev/go/$@1 s8/ev/go/$@2 s8/ev/go/$@3 s8/ev/go/$@4 s8/ev/go/$@5 s8/ev/go/$@6 s8/ev/go/$@7 s8/ev/go/$@8 s8/ev/go/$@9 s8/ev/go/$@10 s8/ev/go/$@more s8/ev/eval/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ev
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row35_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row35/».row.k x) :
    minkR lib gul t x formula35 = nommG lib gul t x «row35/».nomm :=
  (show store.env «row35/».row.f = formula35 from bell35_formula) ▸ «row35/».runs_nomm lib gul t hx

theorem row40_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row40/».row.k x) :
    minkR lib gul t x formula40 = nommG lib gul t x «row40/».nomm :=
  (show store.env «row40/».row.f = formula40 from bell40_formula) ▸ «row40/».runs_nomm lib gul t hx

theorem row41_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row41/».row.k x) :
    minkR lib gul t x formula41 = nommG lib gul t x «row41/».nomm :=
  (show store.env «row41/».row.f = formula41 from bell41_formula) ▸ «row41/».runs_nomm lib gul t hx

theorem row43_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x formula43 = nommG lib gul t x «row43/».nomm :=
  (show store.env «row43/».row.f = formula43 from bell43_formula) ▸ «row43/».runs_nomm lib gul t hx

theorem row44_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row44/».row.k x) :
    minkR lib gul t x formula44 = nommG lib gul t x «row44/».nomm :=
  (show store.env «row44/».row.f = formula44 from bell44_formula) ▸ «row44/».runs_nomm lib gul t hx

theorem row46_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row46/».row.k x) :
    minkR lib gul t x formula46 = nommG lib gul t x «row46/».nomm :=
  (show store.env «row46/».row.f = formula46 from bell46_formula) ▸ «row46/».runs_nomm lib gul t hx

theorem row47_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row47/».row.k x) :
    minkR lib gul t x formula47 = nommG lib gul t x «row47/».nomm :=
  (show store.env «row47/».row.f = formula47 from bell47_formula) ▸ «row47/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh2ccd3337bdf2 x396))))) = formula0 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 262143)))) Pill.nhe182adb2ae09)) (C (A 8) x398))) = formula2 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) x399)))))))))))) = formula3 := rfl
theorem formula47_fold : (C (A 6) x399) = formula47 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 8) (C Pill.nh12cf0bcc04d4 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2014)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) x401)))) = formula4 := rfl
theorem formula5_fold : (C (A 6) x403) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhc636118663aa x405)))))))) = formula6 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 0) (A 60)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhc636118663aa x405))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) (C (C (C (A 0) (A 28)) (C (A 0) (A 59))) x410))) = formula8 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) (C (C (C (A 0) (A 28)) (C (A 0) (A 59))) x410)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula9 := rfl
theorem formula10_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 3) (C (A 0) (A 13)))) x411))) = formula10 := rfl
theorem formula11_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 60)))) (C (C (A 8) (C Pill.nhf601f42978e0 (C (A 6) x412))) (C (A 1) (A 0))))))) = formula11 := rfl
theorem formula46_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 60)))) (C (C (A 8) (C Pill.nhf601f42978e0 (C (A 6) x412))) (C (A 1) (A 0))))) = formula46 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 9) (C (A 87550) (C (A 0) (A 31)))) (C (A 8) x413))) = formula12 := rfl
theorem formula13_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) x419)) = formula13 := rfl
theorem formula14_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 110)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) x419))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula14 := rfl
theorem formula15_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C Pill.nh16c56f0f7d9a (C (A 8) (C (C (A 0) (A 12)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x420))))))) = formula15 := rfl
theorem formula16_fold : (C (A 6) x422) = formula16 := rfl
theorem formula17_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh5bf887817362 (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh4b89679e75e4 (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 1) (A 0)) x425))))))))))))) = formula17 := rfl
theorem formula44_fold : (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh5bf887817362 (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh4b89679e75e4 (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 1) (A 0)) x425))))))))))) = formula44 := rfl
theorem formula18_fold : (C (A 8) (C x426 (C (A 6) x430))) = formula18 := rfl
theorem formula19_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 1) (C (A 8) (C x426 (C (A 6) x430)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula19 := rfl
theorem formula43_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 1) (C (A 8) (C x426 (C (A 6) x430)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula43 := rfl
theorem formula20_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 24)))) (C (C (C (A 0) (A 25)) (C (A 0) (A 26))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 24)))) x436))))) = formula20 := rfl
theorem formula21_fold : (C (A 8) (C Pill.nhf91dc55c081f (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 114)) (C (A 0) (A 56)))) (C (C (A 6) x441) (C (A 0) (A 2))))) (C (A 0) (A 2))))))) = formula21 := rfl
theorem formula22_fold : (C (A 6) x443) = formula22 := rfl
theorem formula23_fold : (C (A 6) x449) = formula23 := rfl
theorem formula24_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 131071)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 959))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 58)) (C (A 8) (C (C (A 1) (C (A 6) x449)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula24 := rfl
theorem formula25_fold : (C (A 6) x451) = formula25 := rfl
theorem formula26_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1801678701)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 1802398061)) (C (A 0) (A 12))))))) (C (C (A 6) x452) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula26 := rfl
theorem formula27_fold : (C (A 8) (C (C (A 9) (C (A 1370) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 8186)))) (C (A 0) (A 2)))))))) = formula27 := rfl
theorem formula28_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 0) (A 59))))) (C (A 0) (A 2)))))))) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (C (A 1) (A 1)) (C (A 0) (A 118))) x454))))) = formula28 := rfl
theorem formula70_fold : (C (A 8) (C (C (A 9) (C (A 24575) (C (A 0) (A 7)))) (C (A 8) x347))) = formula70 := rfl
theorem formula71_fold : (C (A 2) (C (C (A 0) (A 12)) (C (C (A 1) (A 9)) (C (C (A 0) (A 27)) (C (A 1) (C (A 0) (A 1))))))) = formula71 := rfl
theorem formula29_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 114) (A 1))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 0) (A 29))))) (C (A 0) (A 2)))))))) x458)) = formula29 := rfl
theorem formula30_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 6) x459)))))) = formula30 := rfl
theorem formula41_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 6) x459)))) = formula41 := rfl
theorem formula31_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) x460)))) = formula31 := rfl
theorem formula40_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) x460)) = formula40 := rfl
theorem formula32_fold : (C (A 8) x461) = formula32 := rfl
theorem formula33_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 7) x465)))) = formula33 := rfl
theorem formula34_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C x352 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5599) (C (A 0) (A 15)))) Pill.comp.h9e43c122f1d5)) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) x353)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x356)))))))))) = formula34 := rfl
theorem formula35_fold : (C (A 8) (C x352 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5599) (C (A 0) (A 15)))) Pill.comp.h9e43c122f1d5)) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) x353)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x356)))))))) = formula35 := rfl
theorem formula48_fold : (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) Pill.nh2f957d2c0088)) Pill.comp.hc5808a113229)))) = formula48 := rfl
theorem formula49_fold : (C (A 7) (C (C (A 9) (C (A 175) (C (A 0) (A 1)))) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) = formula49 := rfl
theorem formula3_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula47))))))))))) = formula3 := rfl
theorem formula7_fold_nested : (C (A 8) (C (C (A 0) (A 60)) (C (A 8) (C (C (A 1) formula6) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula7 := rfl
theorem formula9_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 1) formula8) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula9 := rfl
theorem formula11_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula46)) = formula11 := rfl
theorem formula14_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 110)) (C (A 8) (C (C (A 1) formula13) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula14 := rfl
theorem formula17_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula44)) = formula17 := rfl
theorem formula19_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula43)) = formula19 := rfl
theorem formula43_fold_nested : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 1) formula18) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula43 := rfl
theorem formula24_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 131071)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 959))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 58)) (C (A 8) (C (C (A 1) formula23) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula24 := rfl
theorem formula30_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula41)) = formula30 := rfl
theorem formula31_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula40)) = formula31 := rfl
theorem formula34_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula35)) = formula34 := rfl

end Gen.Ev
end Link
end Formalization
