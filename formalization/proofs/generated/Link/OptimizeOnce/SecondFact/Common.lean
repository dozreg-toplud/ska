import proofs.generated.Link.OptimizeOnce.FirstFact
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
import proofs.Link.Restated.TopoSet
import proofs.Link.Optimizer.OptRev
import proofs.Sound.Optimizer.OptTopo
import proofs.Link.Restated.RevHops
import proofs.Link.Optimizer.OptHops
import proofs.Link.Optimizer.OptBranch
import proofs.Sound.Optimizer.OptBranch
import proofs.Link.Optimizer.OptOnce
import proofs.Link.Library.OptSy
import proofs.Link.Molds.Jmp
import proofs.Link.Library.LookSet
import proofs.Link.Hoon.TreapMap
import proofs.Link.Molds.Straight

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s5/bb-topo/$/^0/$/^0/$ s5/bb-topo/$/^0/$ s5/bb-topo/$ s5/rev-cfg/$/^0/$/^0/$ s5/rev-cfg/$/^0/$ s5/rev-cfg/$ s5/remove-hops/$/^0/$/^0/$/^0/$ s5/remove-hops/$/^0/$/^0/$ s5/remove-hops/$/^0/$ s5/remove-hops/$ s5/remove-useless-branching/$/^0/$ s5/remove-useless-branching/$ s5/optimize-once/$/^0/$ s5/optimize-once/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! The equations of these `match` helpers are made here, once for the table (proofs/generated/tools/linkgen/once.txt). -/
open Lean Meta in
run_meta do
  let _ ← Match.genMatchCongrEqns ``Formalization.Link.structG.match_1

namespace Formalization
namespace Link
namespace Gen.OptimizeOnce
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row26_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row26/».row.k x) :
    minkR lib gul t x formula26 = nommG lib gul t x «row26/».nomm :=
  (show store.env «row26/».row.f = formula26 from bell26_formula) ▸ «row26/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) x528) = formula0 := rfl
theorem formula1_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x530))) = formula1 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x530)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula2 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2)))))))) = formula3 := rfl
theorem formula4_fold : (C (A 6) x535) = formula4 := rfl
theorem formula5_fold : (C (A 8) x536) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 6) (C Pill.nhf23608b4fd7c (C (C (A 0) (A 6)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 0)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) x537))))))))))) = formula6 := rfl
theorem formula7_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 118)))) (C (C (A 8) (C (C (A 0) (A 239)) (C (A 8) x541))) (C (A 7) (C (C (A 0) (A 1)) Pill.nh1eb1d339e2c6))))))) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) Pill.nhbb61044f643b)) Pill.comp.h9ec1dc9ce37c)) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 0) (A 12)) (C (A 8) x542)))))) = formula8 := rfl
theorem formula9_fold : x544 = formula9 := rfl
theorem formula10_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 206)))) (C x546 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) x548)))))))))) x550)) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C Pill.nhc923b6b80865 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.nhc21f965a4520 (C x551 (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))) = formula11 := rfl
theorem formula12_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x557))) = formula12 := rfl
theorem formula14_fold : (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) Pill.nh2f957d2c0088)) Pill.comp.hc5808a113229)))) = formula14 := rfl
theorem formula15_fold : (C (A 7) (C (C (A 9) (C (A 175) (C (A 0) (A 1)))) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) = formula15 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 6) x553) (C (A 8) (C (C (A 1) Pill.nhf6f9711e7401) (C (A 9) (C (A 10) (C (A 0) (A 1)))))))) = formula16 := rfl
theorem formula13_fold : (C (A 8) x9) = formula13 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 1))))))))) (C (A 7) Pill.nhbdcf8f5cf723))) = formula17 := rfl
theorem formula18_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x14) (C (A 7) x15))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula18 := rfl
theorem formula20_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) Pill.nh397dab186dbb)) (C (A 1) (A 1))))) x77))) (C (A 0) (A 1))))) x560)))) = formula20 := rfl
theorem formula26_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula26 := rfl
theorem formula2_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) formula1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula2 := rfl

end Gen.OptimizeOnce
end Link
end Formalization
