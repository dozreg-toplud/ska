import proofs.generated.Link.ToStraight.FirstFact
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
import proofs.Link.Support.RmForm
import proofs.Link.Support.SecondFactTest
import proofs.Model.Ska.ToStraight
import proofs.Model.Ska.CompStraightMap
import proofs.Link.Molds.CodeTab
import proofs.Link.Compile.RmSpin
import proofs.Link.Molds.Jmp
import proofs.Link.Molds.Op
import proofs.Link.Molds.PoleList
import proofs.Link.Restated.PoleBunt
import proofs.Model.Ska.CompUnproxy
import proofs.Link.Restated.BindLink
import proofs.Link.Compile.TsTrap
import proofs.Link.Optimizer.OptPut
import proofs.Model.Ska.CompModel
import proofs.Link.Support.HgForm
import proofs.Link.Molds.Straight
import proofs.Link.Library.Lists
import proofs.Link.Library.MapOps
import proofs.Link.Support.RmForm
import proofs.Link.Support.HgForm
import proofs.Link.Library.SpinArm
import proofs.Link.Hoon.TreapMap
import proofs.Link.Molds.NextResolved

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/comp/$/to-straight/$/^3/rer/$ s6/comp/$/to-straight/$/^3/chase/$/^0/$ s6/comp/$/to-straight/$/^3/chase/$ s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-par/$ s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ s6/comp/$/to-straight/$/^3/rewrite-args/$ s6/comp/$/to-straight/$/^3/rewrite-op/$ s7/pole/$ s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-body/$ s6/comp/$/to-straight/$/^3/rewrite-hop/$ s6/comp/$/to-straight/$/^3/rewrite-jump/$ s6/comp/$/to-straight/$/^3/rewrite-fin/$ s6/comp/$/to-straight/$/^0/$ s6/comp/$/to-straight/$/^1/$ s6/comp/$/to-straight/$/^2/$ s7/map-regs/$/$/^1/$ s7/map-regs/$/$ s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ s6/comp/$/to-straight/$/^3/chase-fin/$ s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-input/$ s6/comp/$/to-straight/$/^3/$/^0/$ s6/comp/$/to-straight/$/^3/$/^gate/$ s6/count-args/$ s6/comp/$/flatten-need/$ s7/termin/$ s7/blob/$ s15/map/$/^0/$#4 s6/comp/$/to-straight/$/^3/$ s6/comp/$/to-straight/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! The equations of these `match` helpers are made here, once for the table (proofs/generated/tools/linkgen/once.txt). -/
open Lean Meta in
run_meta do
  let _ ← Match.genMatchCongrEqns ``Formalization.Link.chaseN.match_1

namespace Formalization
namespace Link
namespace Gen.ToStraight
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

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

theorem row47_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row47/».row.k x) :
    minkR lib gul t x formula47 = nommG lib gul t x «row47/».nomm :=
  (show store.env «row47/».row.f = formula47 from bell47_formula) ▸ «row47/».runs_nomm lib gul t hx

theorem row48_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row48/».row.k x) :
    minkR lib gul t x formula48 = nommG lib gul t x «row48/».nomm :=
  (show store.env «row48/».row.f = formula48 from bell48_formula) ▸ «row48/».runs_nomm lib gul t hx

theorem row49_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row49/».row.k x) :
    minkR lib gul t x formula49 = nommG lib gul t x «row49/».nomm :=
  (show store.env «row49/».row.f = formula49 from bell49_formula) ▸ «row49/».runs_nomm lib gul t hx

theorem row50_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row50/».row.k x) :
    minkR lib gul t x formula50 = nommG lib gul t x «row50/».nomm :=
  (show store.env «row50/».row.f = formula50 from bell50_formula) ▸ «row50/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 0) (A 4094)) (C (C (A 8) (C (C (A 0) (A 8190)) Pill.comp.hc5808a113229)) (C (A 0) (A 6)))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 0) (A 254)) x508)))) = formula0 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 65406))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 14)) (C (A 0) (A 10))))))) = formula14 := rfl
theorem formula16_fold : (C (A 6) x510) = formula16 := rfl
theorem formula1_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 65534))) (C (A 0) (A 2)))))))) Pill.comp.hd5a26f548382)) (C (A 6) x512))) = formula1 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 65534))) (C (A 0) (A 2)))))))) Pill.comp.hd5a26f548382)) (C (A 6) x512)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula2 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 9) (C (A 20) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 31)))))) Pill.comp.h9ec1dc9ce37c)) = formula3 := rfl
theorem formula4_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 30))) (C (A 8) (C (C (A 9) (C (A 100122619) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 2) x513))))))) = formula4 := rfl
theorem formula5_fold : (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 126))) (C (A 7) x514)))))) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x517)))))) = formula6 := rfl
theorem formula50_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula50 := rfl
theorem formula7_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) x525)) = formula7 := rfl
theorem formula8_fold : (C (A 8) x527) = formula8 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 31)))))) Pill.comp.h9ec1dc9ce37c)) = formula9 := rfl
theorem formula10_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 30))) (C (A 8) (C (C (A 9) (C (A 100122619) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 0) (A 62)) x528))) (C (A 0) (A 2))))))))))) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 9) (C (A 1519) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 21) (C (A 0) (A 7)))) Pill.nhf677d0f59d6d))))) (C (A 0) (A 2)))))))) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 9) (C (A 1519) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 21) (C (A 0) (A 7)))) Pill.comp.h5d1359d739c3))))) (C (A 0) (A 2)))))))) = formula12 := rfl
theorem formula13_fold : (C (A 6) x536) = formula13 := rfl
theorem formula15_fold : (C (A 6) x537) = formula15 := rfl
theorem formula17_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 7) Pill.nh9ad39fd504c5) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) x544))))) = formula17 := rfl
theorem formula18_fold : (C (A 8) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C x545 (C (A 0) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 126)))) (C (A 0) (A 2)))))))) Pill.nhbff87cb767a5))) = formula18 := rfl
theorem formula19_fold : x546 = formula19 := rfl
theorem formula20_fold : (C (A 8) Pill.comp.ha41a103ba997) = formula20 := rfl
theorem formula21_fold : x553 = formula21 := rfl
theorem formula22_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 8) (C (C (A 1) x553) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 0))))) = formula22 := rfl
theorem formula23_fold : (C (A 6) x555) = formula23 := rfl
theorem formula24_fold : (C (A 7) x559) = formula24 := rfl
theorem formula25_fold : (C (A 6) x561) = formula25 := rfl
theorem formula26_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x564)))))))))) = formula26 := rfl
theorem formula27_fold : (C (A 8) x571) = formula27 := rfl
theorem formula49_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula49 := rfl
theorem formula28_fold : (C (A 8) (C (C (C (A 8) (C Pill.nh50e34b732bd4 Pill.comp.h9ec1dc9ce37c)) x572) Pill.comp.hbc3df32630ef)) = formula28 := rfl
theorem formula47_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula47 := rfl
theorem formula48_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula48 := rfl
theorem formula29_fold : (C (A 8) (C (C (A 8) x575) Pill.comp.hbc3df32630ef)) = formula29 := rfl
theorem formula42_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula42 := rfl
theorem formula46_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula46 := rfl
theorem formula30_fold : (C (A 8) (C (C (A 8) x575) Pill.comp.hbc3df32630ef)) = formula30 := rfl
theorem formula45_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula45 := rfl
theorem formula31_fold : (C (A 8) (C (C (A 8) x575) Pill.comp.hbc3df32630ef)) = formula31 := rfl
theorem formula44_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula44 := rfl
theorem formula32_fold : (C (A 8) (C (C (A 8) x575) Pill.comp.hbc3df32630ef)) = formula32 := rfl
theorem formula43_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula43 := rfl
theorem formula33_fold : (C (A 8) (C (C (A 8) x575) Pill.comp.hbc3df32630ef)) = formula33 := rfl
theorem formula41_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula41 := rfl
theorem formula34_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 524264))) (C (A 0) (A 2)))))))))) (C (A 7) x577))))) = formula34 := rfl
theorem formula35_fold : (C (A 8) (C (C (A 0) (A 990)) (C (A 8) x583))) = formula35 := rfl
theorem formula30_canon : formula30 = formula29 := rfl
theorem formula31_canon : formula31 = formula29 := rfl
theorem formula32_canon : formula32 = formula29 := rfl
theorem formula33_canon : formula33 = formula29 := rfl
theorem formula2_fold_nested : (C (A 8) (C (C (A 1) formula1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula2 := rfl
theorem formula22_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 8) (C (C (A 1) formula21) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 0))))) = formula22 := rfl

end Gen.ToStraight
end Link
end Formalization
