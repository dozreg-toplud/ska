import proofs.generated.Link.RegisterFast.FirstFact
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
import proofs.Link.Molds.RegsTyped
import proofs.Link.Analysis.RegFastTyped
import proofs.Link.Molds.Regs
import proofs.Link.Molds.Anno
import proofs.Total.RegFastTyped
import proofs.Link.Molds.Raw
import proofs.Total.RegFast
import proofs.Link.Analysis.RegFastLib
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s8/index-arms/$/^0/$ s8/index-arms/$ s8/register-template/$/^0/$ s8/register-template/$ s8/safe/$ s8/fast-parent/$ s8/register-fast/$/^9/$/^1/$ s8/register-fast/$/^9/$ s8/register-fast/$@way0 s8/register-fast/$@way1 s8/register-fast/$@way2 s8/register-fast/$@way3 s8/register-fast/$@way4 s8/register-fast/$@way5 s8/register-fast/$@way6 s8/register-fast/$@way7 s8/register-fast/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RegisterFast
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row12_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row12/».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «row12/».nomm :=
  (show store.env «row12/».row.f = formula12 from bell12_formula) ▸ «row12/».runs_nomm lib gul t hx

theorem row13_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row13/».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «row13/».nomm :=
  (show store.env «row13/».row.f = formula13 from bell13_formula) ▸ «row13/».runs_nomm lib gul t hx

theorem row14_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row14/».row.k x) :
    minkR lib gul t x formula14 = nommG lib gul t x «row14/».nomm :=
  (show store.env «row14/».row.f = formula14 from bell14_formula) ▸ «row14/».runs_nomm lib gul t hx

theorem row17_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row17/».row.k x) :
    minkR lib gul t x formula17 = nommG lib gul t x «row17/».nomm :=
  (show store.env «row17/».row.f = formula17 from bell17_formula) ▸ «row17/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 7) x360) = formula0 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 1) (C (A 7) x360)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula1 := rfl
theorem formula2_fold : x361 = formula2 := rfl
theorem formula17_fold : (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef Pill.nh76b6e7d47bfe)))) = formula17 := rfl
theorem formula3_fold : (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 0) (A 55)) (C (A 7) (C (C (A 10) (C (C (A 26) (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) x361) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 6) x365)))))) = formula3 := rfl
theorem formula4_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh4c108981eb0c (C (C (A 8) x366) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (A 1) (A 0)) (C (C (A 0) (A 6)) (C (A 0) (A 13)))) (C (A 6) (C Pill.nhbc2ad4403feb (C (C (A 6) x368) (C (A 6) (C Pill.nhabad6a5aac69 x371))))))))))))) = formula4 := rfl
theorem formula5_fold : (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) x373)) = formula5 := rfl
theorem formula6_fold : x379 = formula6 := rfl
theorem formula7_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) Pill.nhdf131a059751)))) = formula7 := rfl
theorem formula12_fold : (C (A 9) (C (A 97710) (C (A 0) (A 255)))) = formula12 := rfl
theorem formula8_fold : Pill.register_fast.battery = formula8 := rfl
theorem formula13_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 116)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 127)))) Pill.nh10f6cbb48ef9)))) (C (C (A 8) (C (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 127)))) Pill.nha16abb88f5dd))) (C (A 6) x381))) (C (A 1) (A 0))))) = formula13 := rfl
theorem formula22_fold : (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.nh1503a2a4fdb1)) = formula22 := rfl
theorem formula14_fold : (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh02e6fbd432d2 (C (A 6) (C (C (A 6) (C Pill.nh122435cb7aae (C (C (A 1) (A 0)) (C (A 6) x380)))) Pill.nh51932a1a8aec))))))) = formula14 := rfl
theorem formula1_fold_nested : (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 1) formula0) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula1 := rfl
theorem formula3_fold_nested : (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 0) (A 55)) (C (A 7) (C (C (A 10) (C (C (A 26) (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) formula2) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 6) x365)))))) = formula3 := rfl

end Gen.RegisterFast
end Link
end Formalization
