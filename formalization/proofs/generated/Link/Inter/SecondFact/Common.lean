import proofs.generated.Link.Inter.FirstFact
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
import proofs.Link.Molds.Inter1
import proofs.Model.Ska.CompModel
import proofs.Link.Support.OnceAxeInCape
import proofs.Model.Ska.AxeIn
import proofs.Link.Compile.Ways
import proofs.Model.Ska.RunShape
import proofs.Link.Restated.Shape
import proofs.Link.Support.Once
import proofs.Link.Restated.Enc
import proofs.Link.Compile.FixRound
import proofs.Link.Compile.LazeMay
import proofs.Link.Restated.AliasLink
import proofs.Link.Compile.InterOrig
import proofs.Model.Ska.Member
import proofs.Link.Library.LookSet
import proofs.Link.Molds.Lazy
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/looks/$ s6/look-ord/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/lax-out/$ s6/inter1-to-inter2/$ s6/sure-of/$ s6/need-to-ordered/$ s6/uni-need-ord/$ s6/ways-to-inter1/$ s6/lazy-to-inter1/$ s6/laze-to-inter1/$ s6/need-ord-regs/$/^0/$ s6/need-ord-regs/$ s6/msg-need-ord/$ s6/msg-need-ord-fix-aware/$ s7/need-ordered/$ s6/need-inter2/$ s6/inter2-fix-round/$/^0/$/^0/$ s6/inter2-fix-round/$/^0/$/^1/$ s6/inter2-fix-round/$/^0/$ s6/inter2-fix-round/$ s6/inter2-orig/$/^0/$ s6/inter2-orig/$ s6/inter2-collapse/$/^0/$ s6/inter2-collapse/$ s6/shape-collapse/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/collapse-shape/$ s6/laze-collapse/$ s6/laze-may/$/^0/$/^0/$ s6/laze-may/$/^0/$ s6/laze-may/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inter
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row38_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row38/».row.k x) :
    minkR lib gul t x formula38 = nommG lib gul t x «row38/».nomm :=
  (show store.env «row38/».row.f = formula38 from bell38_formula) ▸ «row38/».runs_nomm lib gul t hx

theorem row39_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row39/».row.k x) :
    minkR lib gul t x formula39 = nommG lib gul t x «row39/».nomm :=
  (show store.env «row39/».row.f = formula39 from bell39_formula) ▸ «row39/».runs_nomm lib gul t hx

theorem row40_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row40/».row.k x) :
    minkR lib gul t x formula40 = nommG lib gul t x «row40/».nomm :=
  (show store.env «row40/».row.f = formula40 from bell40_formula) ▸ «row40/».runs_nomm lib gul t hx

theorem row41_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row41/».row.k x) :
    minkR lib gul t x formula41 = nommG lib gul t x «row41/».nomm :=
  (show store.env «row41/».row.f = formula41 from bell41_formula) ▸ «row41/».runs_nomm lib gul t hx

theorem row42_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row42/».row.k x) :
    minkR lib gul t x formula42 = nommG lib gul t x «row42/».nomm :=
  (show store.env «row42/».row.f = formula42 from bell42_formula) ▸ «row42/».runs_nomm lib gul t hx

theorem row43_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x formula43 = nommG lib gul t x «row43/».nomm :=
  (show store.env «row43/».row.f = formula43 from bell43_formula) ▸ «row43/».runs_nomm lib gul t hx

theorem row44_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row44/».row.k x) :
    minkR lib gul t x formula44 = nommG lib gul t x «row44/».nomm :=
  (show store.env «row44/».row.f = formula44 from bell44_formula) ▸ «row44/».runs_nomm lib gul t hx

theorem row45_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row45/».row.k x) :
    minkR lib gul t x formula45 = nommG lib gul t x «row45/».nomm :=
  (show store.env «row45/».row.f = formula45 from bell45_formula) ▸ «row45/».runs_nomm lib gul t hx

theorem row46_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row46/».row.k x) :
    minkR lib gul t x formula46 = nommG lib gul t x «row46/».nomm :=
  (show store.env «row46/».row.f = formula46 from bell46_formula) ▸ «row46/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) x486) = formula0 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x487) (C (A 8) x489)))))) = formula1 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x490)) = formula2 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x491)) = formula3 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x492))))) = formula4 := rfl
theorem formula5_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh25f5ec000d44 (C (C (A 1) (A 1)) (C (A 8) (C Pill.nh17a312f5f21e (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x143)))))))))) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x144)) = formula6 := rfl
theorem formula7_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) x494)))))))) = formula7 := rfl
theorem formula8_fold : (C (A 7) (C (C (A 0) (A 1)) (C (C (A 8) (C (C (A 9) (C (A 89562) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) x496)) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x497)))))))) = formula8 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 9) (C (A 22398) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x66) (C (A 0) (A 2)))))))) = formula9 := rfl
theorem formula10_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x499))))) = formula10 := rfl
theorem formula46_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x499))) = formula46 := rfl
theorem formula11_fold : (C (A 6) x508) = formula11 := rfl
theorem formula42_fold : (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)) = formula42 := rfl
theorem formula43_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x500))) = formula43 := rfl
theorem formula44_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2)))))))) = formula44 := rfl
theorem formula45_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)) = formula45 := rfl
theorem formula12_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) x130))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))) = formula12 := rfl
theorem formula55_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) x130)) = formula55 := rfl
theorem formula13_fold : (C (A 8) x510) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 9) (C (A 48830) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x511))))) (C (A 0) (A 2)))))))) = formula14 := rfl
theorem formula15_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x513))) = formula15 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x513)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula16 := rfl
theorem formula17_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x516 (C (A 6) x522))))))))))) = formula17 := rfl
theorem formula41_fold : (C (A 6) (C Pill.nh83189edbb534 (C x516 (C (A 6) x522)))) = formula41 := rfl
theorem formula18_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh99d4c1afc9f8))))))))) = formula18 := rfl
theorem formula40_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh99d4c1afc9f8))))))) = formula40 := rfl
theorem formula19_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh7f26add8a1c3 (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 702) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x523))))) Pill.comp.hbc3df32630ef)) = formula19 := rfl
theorem formula20_fold : (C (A 8) x524) = formula20 := rfl
theorem formula38_fold : (C (A 8) (C (C Pill.nh2638ddcc6d88 Pill.nh37fa8bd21338) Pill.comp.hbc3df32630ef)) = formula38 := rfl
theorem formula21_fold : (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 12))) (C (A 0) (A 7)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 13))) (C (A 0) (A 7))))))) = formula21 := rfl
theorem formula23_fold : (C (A 7) (C (C (A 0) (A 1)) x528)) = formula23 := rfl
theorem formula22_fold : (C (A 8) x526) = formula22 := rfl
theorem formula24_fold : (C (A 8) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) x528))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula24 := rfl
theorem formula25_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 8) x530) (C (A 0) (A 0)))))))) = formula25 := rfl
theorem formula26_fold : (C (A 7) (C (C (A 0) (A 1)) x531)) = formula26 := rfl
theorem formula27_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 2866047) (C (A 0) (A 31)))) Pill.nhbb4dccd22cce)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 14)))) (C (C (A 0) (A 2)) Pill.nh13df42ae7c39))))) = formula27 := rfl
theorem formula28_fold : (C (A 8) (C (C (A 0) (A 12)) (C (A 7) x532))) = formula28 := rfl
theorem formula29_fold : x534 = formula29 := rfl
theorem formula30_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x535 x543)))))) = formula30 := rfl
theorem formula31_fold : (C (A 6) x545) = formula31 := rfl
theorem formula32_fold : (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 261119))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x546)) = formula32 := rfl
theorem formula33_fold : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x547))))) (C (A 0) (A 2)))))))) = formula33 := rfl
theorem formula34_fold : (C (A 8) (C (C (A 9) (C (A 22398) (C (A 0) (A 7)))) (C (A 9) (C (A 2) x67)))) = formula34 := rfl
theorem formula35_fold : (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x131) (C (A 0) (A 2)))))))) = formula35 := rfl
theorem formula36_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 1048575)))) (C (A 9) x132))) = formula36 := rfl
theorem formula37_fold : (C (A 8) (C Pill.nha19ba92bbab7 (C (A 8) x133))) = formula37 := rfl
theorem formula39_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula39 := rfl
theorem formula10_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula46)) = formula10 := rfl
theorem formula12_fold_nested : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula55) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))) = formula12 := rfl
theorem formula16_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula15) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula16 := rfl
theorem formula17_fold_nested : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula41))))))) = formula17 := rfl
theorem formula18_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula40)) = formula18 := rfl
theorem formula24_fold_nested : (C (A 8) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 8) (C (C (A 1) formula23) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula24 := rfl

end Gen.Inter
end Link
end Formalization
