import proofs.generated.Link.SwitchChains.FirstFact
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
import proofs.Model.Ska.Opt
import proofs.Link.Molds.Op
import proofs.Link.Restated.PoleBunt
import proofs.Link.Restated.SwitchC
import proofs.Link.Restated.AliasLink
import proofs.Sound.Optimizer.OptSwitch
import proofs.Link.Library.Lists
import proofs.Link.Library.SetOps
import proofs.Link.Molds.SwitchMold
import proofs.Link.Library.Bits
import proofs.Link.Restated.SwitchCases
import proofs.Link.Optimizer.OptHops
import proofs.Link.Optimizer.SwitchPlain
import proofs.Link.Optimizer.SwitchWalk
import proofs.Link.Optimizer.SwitchTurn
import proofs.Link.Optimizer.OptPut
import proofs.Link.Library.SwitchSet
import proofs.Link.Optimizer.OptOnce
import proofs.Link.Library.OptSy
import proofs.Link.Optimizer.SwitchGate
import proofs.Link.Molds.Jmp
import proofs.Link.Library.LookSet
import proofs.Link.Hoon.TreapMap
import proofs.Link.Molds.PoleList
import proofs.Link.Library.Rep
import proofs.Link.Library.By
import proofs.Link.Library.In

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s5/bb-topo/$/^0/$/^0/$ s5/bb-topo/$/^0/$ s5/bb-topo/$ s5/rev-cfg/$/^0/$/^0/$ s5/rev-cfg/$/^0/$ s5/rev-cfg/$ s7/jmp-regs/$ s7/get-regs/$ s7/pole/$ s5/switch-chains/$/^0/$ s5/switch-chains/$/^1/$/^0/$ s5/switch-chains/$/^1/$ s5/switch-chains/$/^8/$ s5/switch-chains/$/^6/$/^0/$/^0/$ s5/switch-chains/$/^4/$/^0/$ s5/switch-chains/$/^6/$/^0/$ s5/switch-chains/$/^6/$ s5/switch-chains/$/^7/$ s5/switch-chains/$/^2/$ s5/switch-chains/$/^4/$ s5/switch-chains/$/^3/$ s5/switch-chains/$/^5/$ s5/switch-chains/$/^9/$/^2/$ s5/switch-chains/$/^9/$/^5/$ s5/switch-chains/$/^9/$/^7/$ s5/switch-chains/$/^9/$ s5/switch-chains/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! The equations of these `match` helpers are made here, once for the table (proofs/generated/tools/linkgen/once.txt). -/
open Lean Meta in
run_meta do
  let _ ← Match.genMatchCongrEqns ``Formalization.SkaModel.Opt.immInto.match_1
  let _ ← Match.genMatchCongrEqns ``Formalization.SkaModel.Opt.stree.match_3

namespace Formalization
namespace Link
namespace Gen.SwitchChains
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 6) x469) = formula0 := rfl
theorem formula1_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x471))) = formula1 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x471)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula2 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2)))))))) = formula3 := rfl
theorem formula4_fold : (C (A 6) x476) = formula4 := rfl
theorem formula5_fold : (C (A 8) x477) = formula5 := rfl
theorem formula6_fold : (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2)))))))) = formula6 := rfl
theorem formula7_fold : (C (A 6) x490) = formula7 := rfl
theorem formula8_fold : (C (A 8) x492) = formula8 := rfl
theorem formula9_fold : (C (A 8) x9) = formula9 := rfl
theorem formula10_fold : (C (A 8) x10) = formula10 := rfl
theorem formula11_fold : (C (A 7) (C (C (A 10) (C (C (A 13) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 114)) Pill.nh335f16895584)) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) x12))) = formula11 := rfl
theorem formula12_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 8589934591)))) Pill.nh1435e945cb2f)) (C (C (A 4) (C (A 0) (A 12))) (C (A 0) (A 13))))) = formula12 := rfl
theorem formula13_fold : (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 8589934591)))) Pill.nh17080235d4b7)) = formula13 := rfl
theorem formula14_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x493)))) = formula14 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nh9ed34f33cdf3)) Pill.comp.hc5808a113229)) (C (A 6) x503))) = formula15 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 8) (C Pill.nh2575761ea409 Pill.comp.hc5808a113229)) (C (A 6) (C Pill.nh6335d9bbe393 (C (C (A 8) x506) (C (A 1) (A 0))))))) = formula16 := rfl
theorem formula17_fold : (C (A 8) (C Pill.nh194d7371d45e (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) x509))))) = formula17 := rfl
theorem formula18_fold : (C (A 8) (C Pill.nh194d7371d45e (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) x512))))) = formula18 := rfl
theorem formula19_fold : x515 = formula19 := rfl
theorem formula20_fold : (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) x515) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula20 := rfl
theorem formula21_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) x521)) (C (A 0) (A 0))))) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1099511627775)))) Pill.nh06452539a15f)) Pill.comp.h9ec1dc9ce37c)) = formula22 := rfl
theorem formula23_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 549755813887)))) Pill.nh06452539a15f)) Pill.comp.h9ec1dc9ce37c)) = formula23 := rfl
theorem formula24_fold : (C (A 6) x522) = formula24 := rfl
theorem formula25_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 16382)))) (C (C (A 0) (A 30)) x529))) = formula25 := rfl
theorem formula26_fold : (C (A 8) x15) = formula26 := rfl
theorem formula29_fold : (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) Pill.nh2f957d2c0088)) Pill.comp.hc5808a113229)))) = formula29 := rfl
theorem formula31_fold : (C (A 7) (C (C (A 9) (C (A 175) (C (A 0) (A 1)))) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) = formula31 := rfl
theorem formula2_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) formula1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula2 := rfl
theorem formula20_fold_nested : (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) formula19) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula20 := rfl

end Gen.SwitchChains
end Link
end Formalization
