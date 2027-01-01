import proofs.generated.Link.Held.FirstFact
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
import proofs.Sound.Analysis.HeldGraph
import proofs.Link.Analysis.HeftSites
import proofs.Link.Analysis.HeldGraphLink
import proofs.Link.Compile.Callee
import proofs.Link.Analysis.BellGraph
import proofs.Link.Molds.Sock
import proofs.Link.Molds.Nomm
import proofs.Link.Molds.Bell

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s8/slot-held/$ s8/meet-held/$ s8/cut-held/$/^0/$ s8/cut-held/$ s8/edit-held/$ s8/heft-konst/$/^0/$ s8/heft-konst/$ s8/heft/$ s8/heft-sites/$/^0/$ s8/heft-sites/$ s8/held-graph/$/^0/$/^0/$ s8/held-graph/$/^0/$ s8/held-graph/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Held
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row13_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row13/».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «row13/».nomm :=
  (show store.env «row13/».row.f = formula13 from bell13_formula) ▸ «row13/».runs_nomm lib gul t hx

theorem row16_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row16/».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «row16/».nomm :=
  (show store.env «row16/».row.f = formula16 from bell16_formula) ▸ «row16/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 65535)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x326)))))))))) = formula0 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) Pill.nh6827927682ab)))))) = formula1 := rfl
theorem formula2_fold : (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) Pill.nh5965d0df588d))) = formula2 := rfl
theorem formula3_fold : (C (A 6) x327) = formula3 := rfl
theorem formula4_fold : (C (A 6) x329) = formula4 := rfl
theorem formula5_fold : (C (A 6) x330) = formula5 := rfl
theorem formula6_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x330)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula6 := rfl
theorem formula7_fold : (C (A 6) (C Pill.nh79b839f36a69 x333)) = formula7 := rfl
theorem formula13_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh9250d6a469a5 x332))))) = formula13 := rfl
theorem formula8_fold : (C (A 6) (C Pill.nh7478fc857569 x339)) = formula8 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nh7478fc857569 x339))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula9 := rfl
theorem formula10_fold : (C (A 6) (C (C (A 5) (C (C (A 0) (A 24)) (C (A 0) (A 2044)))) (C (C (C (A 0) (A 26)) (C (A 0) (A 27))) (C (A 8) x266)))) = formula10 := rfl
theorem formula11_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x270)) = formula11 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh534c9fb2cb9e (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) Pill.nh88192b6eceeb))) Pill.comp.hbc3df32630ef)) = formula15 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula16 := rfl
theorem formula12_fold : (C (A 8) (C (C (C (C (A 0) (A 12)) (C (A 1) (C (A 1) (A 1)))) (C (A 1) (C (A 0) (A 0)))) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x270))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula12 := rfl
theorem formula6_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula5) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula6 := rfl
theorem formula9_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) formula8) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula9 := rfl
theorem formula12_fold_nested : (C (A 8) (C (C (C (C (A 0) (A 12)) (C (A 1) (C (A 1) (A 1)))) (C (A 1) (C (A 0) (A 0)))) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) formula11) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula12 := rfl

end Gen.Held
end Link
end Formalization
