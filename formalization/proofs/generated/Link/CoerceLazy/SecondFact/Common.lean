import proofs.generated.Link.CoerceLazy.FirstFact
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
import proofs.Link.Molds.Lazy
import proofs.Link.Molds.PoleList
import proofs.Link.Run.KernNeed
import proofs.Link.Molds.Op
import proofs.Link.Support.OnceUsesUp
import proofs.Link.Run.SoftSplit
import proofs.Link.Molds.Soft
import proofs.Link.Restated.JabLens
import proofs.Link.Support.OnceAxeInCape
import proofs.Model.Ska.AxeIn
import proofs.Link.Restated.Gate
import proofs.Link.Compile.CoerceSure
import proofs.Sound.Run.LaxOpen
import proofs.Link.Restated.AliasLink
import proofs.Link.Support.OnceNommG
import proofs.Link.Support.SfForm
import proofs.Link.Library.LookSet
import proofs.Link.Molds.Sock

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s7/need/$ s7/lazy-way/$ s15/set/$/^0/$#1 s7/sure/$ s7/lazy-ent/$ s6/comp/$/add-ops/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/uses-up/$ s6/looks/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/comp/$/sure-require-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-ask/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/axe-in-need/$/^0/$ s6/axe-in-need/$ s6/comp/$/lax-open/$/^0/$/^0/$ s6/comp/$/lax-open/$/^0/$ s6/comp/$/lax-open/$ s6/comp/$/whole-need/$ s6/comp/$/whole-pre/$/^0/$ s6/comp/$/whole-pre/$ s6/comp/$/coerce-sure/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^1/$ s6/comp/$/coerce-sure/$/^1/$@plain-label s6/comp/$/coerce-sure/$/^1/$@soft-label s6/comp/$/coerce-sure/$ s6/comp/$/coerce-lazy/$/^0/$ s6/comp/$/coerce-lazy/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceLazy
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row41_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row41/».row.k x) :
    minkR lib gul t x formula41 = nommG lib gul t x «row41/».nomm :=
  (show store.env «row41/».row.f = formula41 from bell41_formula) ▸ «row41/».runs_nomm lib gul t hx

theorem row42_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row42/».row.k x) :
    minkR lib gul t x formula42 = nommG lib gul t x «row42/».nomm :=
  (show store.env «row42/».row.f = formula42 from bell42_formula) ▸ «row42/».runs_nomm lib gul t hx

theorem row56_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row56/».row.k x) :
    minkR lib gul t x formula56 = nommG lib gul t x «row56/».nomm :=
  (show store.env «row56/».row.f = formula56 from bell56_formula) ▸ «row56/».runs_nomm lib gul t hx

theorem row57_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row57/».row.k x) :
    minkR lib gul t x formula57 = nommG lib gul t x «row57/».nomm :=
  (show store.env «row57/».row.f = formula57 from bell57_formula) ▸ «row57/».runs_nomm lib gul t hx

theorem row58_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row58/».row.k x) :
    minkR lib gul t x formula58 = nommG lib gul t x «row58/».nomm :=
  (show store.env «row58/».row.f = formula58 from bell58_formula) ▸ «row58/».runs_nomm lib gul t hx

theorem row59_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row59/».row.k x) :
    minkR lib gul t x formula59 = nommG lib gul t x «row59/».nomm :=
  (show store.env «row59/».row.f = formula59 from bell59_formula) ▸ «row59/».runs_nomm lib gul t hx

theorem row60_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row60/».row.k x) :
    minkR lib gul t x formula60 = nommG lib gul t x «row60/».nomm :=
  (show store.env «row60/».row.f = formula60 from bell60_formula) ▸ «row60/».runs_nomm lib gul t hx

theorem row61_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row61/».row.k x) :
    minkR lib gul t x formula61 = nommG lib gul t x «row61/».nomm :=
  (show store.env «row61/».row.f = formula61 from bell61_formula) ▸ «row61/».runs_nomm lib gul t hx

theorem row62_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row62/».row.k x) :
    minkR lib gul t x formula62 = nommG lib gul t x «row62/».nomm :=
  (show store.env «row62/».row.f = formula62 from bell62_formula) ▸ «row62/».runs_nomm lib gul t hx

theorem row77_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row77/».row.k x) :
    minkR lib gul t x formula77 = nommG lib gul t x «row77/».nomm :=
  (show store.env «row77/».row.f = formula77 from bell77_formula) ▸ «row77/».runs_nomm lib gul t hx

theorem row84_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row84/».row.k x) :
    minkR lib gul t x formula84 = nommG lib gul t x «row84/».nomm :=
  (show store.env «row84/».row.f = formula84 from bell84_formula) ▸ «row84/».runs_nomm lib gul t hx

theorem row87_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row87/».row.k x) :
    minkR lib gul t x formula87 = nommG lib gul t x «row87/».nomm :=
  (show store.env «row87/».row.f = formula87 from bell87_formula) ▸ «row87/».runs_nomm lib gul t hx

theorem row88_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row88/».row.k x) :
    minkR lib gul t x formula88 = nommG lib gul t x «row88/».nomm :=
  (show store.env «row88/».row.f = formula88 from bell88_formula) ▸ «row88/».runs_nomm lib gul t hx

theorem row90_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row90/».row.k x) :
    minkR lib gul t x formula90 = nommG lib gul t x «row90/».nomm :=
  (show store.env «row90/».row.f = formula90 from bell90_formula) ▸ «row90/».runs_nomm lib gul t hx

theorem row99_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row99/».row.k x) :
    minkR lib gul t x formula99 = nommG lib gul t x «row99/».nomm :=
  (show store.env «row99/».row.f = formula99 from bell99_formula) ▸ «row99/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x692)) = formula0 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x694)))) = formula1 := rfl
theorem formula56_fold : (C (A 8) (C x693 (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula56 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x696))))) Pill.comp.hbc3df32630ef)) = formula2 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 8) (C (C (A 7) x697) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula3 := rfl
theorem formula42_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula42 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula4 := rfl
theorem formula57_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula57 := rfl
theorem formula58_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula58 := rfl
theorem formula5_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula5 := rfl
theorem formula59_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula59 := rfl
theorem formula6_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula6 := rfl
theorem formula60_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula60 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula7 := rfl
theorem formula61_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula61 := rfl
theorem formula8_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula8 := rfl
theorem formula62_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula62 := rfl
theorem formula9_fold : (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula9 := rfl
theorem formula10_fold : (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef)) = formula10 := rfl
theorem formula11_fold : Pill.comp.add_ops.battery = formula11 := rfl
theorem formula12_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x702)))))))))) = formula12 := rfl
theorem formula13_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x704))) (C (A 0) (A 0))))) = formula13 := rfl
theorem formula14_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x714))))) = formula14 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x714)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula15 := rfl
theorem formula16_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 24))) (C (C (A 6) x716) (C (A 1) (A 1)))))))) = formula16 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x717)) = formula17 := rfl
theorem formula18_fold : (C (A 6) x727) = formula18 := rfl
theorem formula19_fold : (C (A 7) x728) = formula19 := rfl
theorem formula20_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.hbaa7659d2865))) = formula20 := rfl
theorem formula41_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula41 := rfl
theorem formula21_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1439734) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x729) (C (C (A 0) (A 56)) (C (A 0) (A 5))))))))))) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) = formula22 := rfl
theorem formula23_fold : (C (A 6) (C (C (A 9) (C (A 96234) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x731)))))) = formula23 := rfl
theorem formula24_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh25f5ec000d44 (C (C (A 1) (A 1)) (C (A 8) (C Pill.nh17a312f5f21e (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x732)))))))))) = formula24 := rfl
theorem formula25_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x733)) = formula25 := rfl
theorem formula26_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 58)))) x736))))) = formula26 := rfl
theorem formula27_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 58)))) x736)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula27 := rfl
theorem formula28_fold : (C (A 6) x741) = formula28 := rfl
theorem formula29_fold : (C (A 8) (C (C (A 1) (C (A 6) x741)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula29 := rfl
theorem formula30_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) x742)) = formula30 := rfl
theorem formula31_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) x749)) = formula31 := rfl
theorem formula32_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 120))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))) (C (A 6) x754)))) (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126)))))) = formula32 := rfl
theorem formula33_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) x755))) = formula33 := rfl
theorem formula34_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 1535) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 2039)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 13)) x756))) = formula34 := rfl
theorem formula35_fold : x757 = formula35 := rfl
theorem formula36_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 0) (A 2044)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 34359738367)))) Pill.comp.hc5808a113229)) (C (A 6) x758)))))) = formula36 := rfl
theorem formula37_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x765))) = formula37 := rfl
theorem formula38_fold : (C (A 8) Pill.comp.hc1e62d60994b) = formula38 := rfl
theorem formula39_fold : (C (A 7) x767) = formula39 := rfl
theorem formula40_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x770))) = formula40 := rfl
theorem formula88_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) = formula88 := rfl
theorem formula89_fold : (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x375)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula89 := rfl
theorem formula84_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula84 := rfl
theorem formula87_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula87 := rfl
theorem formula104_fold : (C (A 8) x78) = formula104 := rfl
theorem formula5_canon : formula5 = formula4 := rfl
theorem formula6_canon : formula6 = formula4 := rfl
theorem formula7_canon : formula7 = formula4 := rfl
theorem formula8_canon : formula8 = formula4 := rfl
theorem formula15_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula14) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula15 := rfl
theorem formula27_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) formula26) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula27 := rfl
theorem formula29_fold_nested : (C (A 8) (C (C (A 1) formula28) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula29 := rfl

end Gen.CoerceLazy
end Link
end Formalization
