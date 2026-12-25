import proofs.generated.Link.WalkKern.FirstFact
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
import proofs.Link.Restated.Bits
import proofs.Link.Restated.Enc
import proofs.Model.Ska.CompModel
import proofs.Link.Run.AllIn
import proofs.Link.Restated.JabLens
import proofs.Link.Molds.Lazy
import proofs.Model.Ska.CompLazyRun
import proofs.Link.Molds.PoleList
import proofs.Link.Run.KernNeed
import proofs.Link.Molds.Op
import proofs.Link.Run.WalkGates
import proofs.Link.Run.WalkLazy
import proofs.Link.Support.HgForm
import proofs.Link.Support.SfForm
import proofs.Link.Molds.Soft
import proofs.Link.Library.LookSet

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-ask/$ s6/comp/$/soft-end/$ s7/need/$ s7/lazy-way/$ s15/set/$/^0/$#3 s7/sure/$ s7/lazy-ent/$ s7/need-lazy/$ s6/comp/$/add-ops/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$ s6/comp/$/proxy/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$#1 s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/kerf/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WalkKern
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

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

theorem row47_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row47/».row.k x) :
    minkR lib gul t x formula47 = nommG lib gul t x «row47/».nomm :=
  (show store.env «row47/».row.f = formula47 from bell47_formula) ▸ «row47/».runs_nomm lib gul t hx

theorem row48_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row48/».row.k x) :
    minkR lib gul t x formula48 = nommG lib gul t x «row48/».nomm :=
  (show store.env «row48/».row.f = formula48 from bell48_formula) ▸ «row48/».runs_nomm lib gul t hx

theorem row78_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row78/».row.k x) :
    minkR lib gul t x formula78 = nommG lib gul t x «row78/».nomm :=
  (show store.env «row78/».row.f = formula78 from bell78_formula) ▸ «row78/».runs_nomm lib gul t hx

theorem row94_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row94/».row.k x) :
    minkR lib gul t x formula94 = nommG lib gul t x «row94/».nomm :=
  (show store.env «row94/».row.f = formula94 from bell94_formula) ▸ «row94/».runs_nomm lib gul t hx

theorem row96_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row96/».row.k x) :
    minkR lib gul t x formula96 = nommG lib gul t x «row96/».nomm :=
  (show store.env «row96/».row.f = formula96 from bell96_formula) ▸ «row96/».runs_nomm lib gul t hx

theorem row109_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row109/».row.k x) :
    minkR lib gul t x formula109 = nommG lib gul t x «row109/».nomm :=
  (show store.env «row109/».row.f = formula109 from bell109_formula) ▸ «row109/».runs_nomm lib gul t hx

theorem row112_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row112/».row.k x) :
    minkR lib gul t x formula112 = nommG lib gul t x «row112/».nomm :=
  (show store.env «row112/».row.f = formula112 from bell112_formula) ▸ «row112/».runs_nomm lib gul t hx

theorem row113_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row113/».row.k x) :
    minkR lib gul t x formula113 = nommG lib gul t x «row113/».nomm :=
  (show store.env «row113/».row.f = formula113 from bell113_formula) ▸ «row113/».runs_nomm lib gul t hx

theorem row117_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row117/».row.k x) :
    minkR lib gul t x formula117 = nommG lib gul t x «row117/».nomm :=
  (show store.env «row117/».row.f = formula117 from bell117_formula) ▸ «row117/».runs_nomm lib gul t hx

theorem row119_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row119/».row.k x) :
    minkR lib gul t x formula119 = nommG lib gul t x «row119/».nomm :=
  (show store.env «row119/».row.f = formula119 from bell119_formula) ▸ «row119/».runs_nomm lib gul t hx

theorem row126_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row126/».row.k x) :
    minkR lib gul t x formula126 = nommG lib gul t x «row126/».nomm :=
  (show store.env «row126/».row.f = formula126 from bell126_formula) ▸ «row126/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x629)) = formula0 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x631)))) = formula1 := rfl
theorem formula78_fold : (C (A 8) (C x630 (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula78 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x632) (C (C (A 0) (A 56)) (C (A 0) (A 5))))))))))) = formula2 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x634)))))) = formula3 := rfl
theorem formula4_fold : (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30)))) = formula4 := rfl
theorem formula5_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x636))))) Pill.comp.hbc3df32630ef)) = formula5 := rfl
theorem formula6_fold : (C (A 8) (C (C (A 8) (C (C (A 7) x637) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula6 := rfl
theorem formula48_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula48 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x639 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula7 := rfl
theorem formula43_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula43 := rfl
theorem formula47_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula47 := rfl
theorem formula8_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x639 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula8 := rfl
theorem formula46_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula46 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x639 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula9 := rfl
theorem formula45_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula45 := rfl
theorem formula10_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x639 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula10 := rfl
theorem formula44_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula44 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x639 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula11 := rfl
theorem formula42_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula42 := rfl
theorem formula12_fold : (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula12 := rfl
theorem formula13_fold : (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef)) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula14 := rfl
theorem formula41_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula41 := rfl
theorem formula15_fold : Pill.comp.add_ops.battery = formula15 := rfl
theorem formula17_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x642)))))))))) = formula17 := rfl
theorem formula18_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x644))) (C (A 0) (A 0))))) = formula18 := rfl
theorem formula19_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x646)) = formula19 := rfl
theorem formula21_fold : (C (A 6) x656) = formula21 := rfl
theorem formula22_fold : (C (A 7) x657) = formula22 := rfl
theorem formula23_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x658)) = formula23 := rfl
theorem formula24_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.h700d8ac5cc8b))) = formula24 := rfl
theorem formula40_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula40 := rfl
theorem formula25_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x660))))))))) = formula25 := rfl
theorem formula26_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x670))))) = formula26 := rfl
theorem formula27_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x670)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula27 := rfl
theorem formula28_fold : (C (A 7) (C (C (A 8) x673) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1)))))) = formula28 := rfl
theorem formula29_fold : x672 = formula29 := rfl
theorem formula33_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x679))) (C (A 0) (A 0))))))))) = formula33 := rfl
theorem formula51_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x688) (C (A 0) (A 0))))))))) = formula51 := rfl
theorem formula53_fold : (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x694))) = formula53 := rfl
theorem formula55_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x704))) = formula55 := rfl
theorem formula34_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x706))))))) = formula34 := rfl
theorem formula35_fold : Pill.comp.emir.battery = formula35 := rfl
theorem formula36_fold : Pill.comp.emit.battery = formula36 := rfl
theorem formula37_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x79) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x80)))))))))) = formula37 := rfl
theorem formula89_fold : (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x713)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula89 := rfl
theorem formula113_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) = formula113 := rfl
theorem formula64_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x715))))) = formula64 := rfl
theorem formula96_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x715))) = formula96 := rfl
theorem formula109_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula109 := rfl
theorem formula112_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula112 := rfl
theorem formula132_fold : (C (A 8) x61) = formula132 := rfl
theorem formula8_canon : formula8 = formula7 := rfl
theorem formula9_canon : formula9 = formula7 := rfl
theorem formula10_canon : formula10 = formula7 := rfl
theorem formula11_canon : formula11 = formula7 := rfl
theorem formula27_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula26) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula27 := rfl
theorem formula64_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula96)) = formula64 := rfl

end Gen.WalkKern
end Link
end Formalization
