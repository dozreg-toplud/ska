import proofs.generated.Link.RunShape.FirstFact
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
import proofs.Link.Run.LazeWant
import proofs.Model.Ska.RunShape
import proofs.Link.Support.OnceLay
import proofs.Link.Compile.LayOf
import proofs.Link.Support.Once
import proofs.Link.Run.Gates
import proofs.Link.Library.LevyM
import proofs.Model.Ska.FolLoop
import proofs.Link.Molds.CodeTab
import proofs.Link.Molds.Jmp
import proofs.Link.Run.LazeCopyEq
import proofs.Link.Molds.PoleList
import proofs.Link.Run.LazeFromSure
import proofs.Model.Ska.CompLazyArms
import proofs.Link.Restated.Bits
import proofs.Link.Restated.Enc
import proofs.Link.Run.LazeInto
import proofs.Link.Restated.AliasLink
import proofs.Model.Ska.SofModel
import proofs.Model.Ska.SoundFar
import proofs.Link.Run.SoundFar
import proofs.Link.Support.OnceSoundFar
import proofs.Link.Support.HgForm
import proofs.Link.Molds.Lazy
import proofs.Link.Molds.Bell
import proofs.Link.Molds.Nomm
import proofs.Link.Molds.Sock
import proofs.Link.Run.LazePastIf
import proofs.Link.Library.LookSet
import proofs.Sound.Analysis.EvalFin
import proofs.Link.Support.OnceHave
import proofs.Link.Analysis.EvalFin
import proofs.Link.Library.FoldDark
import proofs.Link.Compile.Callee
import proofs.Link.Support.OnceCellSound
import proofs.Model.Ska.Rets

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s7/need-ordered/$ s15/set/$/^0/$#2 s6/sure-ordered/$ s6/laze-way/$ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/looks/$ s6/look-ord/$ s6/uni-need-ord/$ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/laze-none-equivalent/$ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/laze-ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/laze-ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-from/$/^0/$ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$@for-sure s6/comp/$/laze-into/$@for-sure s6/hinted/$ s6/comp/$/laze-past/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$ s6/comp/$/sound/$@with-code s6/comp/$/laze-past-if/$ s6/comp/$/ent-if/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$@with-code s6/comp/$/callee-sure/$ s6/comp/$/cell-sound/$ s6/comp/$/rets-ord/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RunShape
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row73_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row73/».row.k x) :
    minkR lib gul t x formula73 = nommG lib gul t x «row73/».nomm :=
  (show store.env «row73/».row.f = formula73 from bell73_formula) ▸ «row73/».runs_nomm lib gul t hx

theorem row75_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row75/».row.k x) :
    minkR lib gul t x formula75 = nommG lib gul t x «row75/».nomm :=
  (show store.env «row75/».row.f = formula75 from bell75_formula) ▸ «row75/».runs_nomm lib gul t hx

theorem row76_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row76/».row.k x) :
    minkR lib gul t x formula76 = nommG lib gul t x «row76/».nomm :=
  (show store.env «row76/».row.f = formula76 from bell76_formula) ▸ «row76/».runs_nomm lib gul t hx

theorem row77_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row77/».row.k x) :
    minkR lib gul t x formula77 = nommG lib gul t x «row77/».nomm :=
  (show store.env «row77/».row.f = formula77 from bell77_formula) ▸ «row77/».runs_nomm lib gul t hx

theorem row79_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row79/».row.k x) :
    minkR lib gul t x formula79 = nommG lib gul t x «row79/».nomm :=
  (show store.env «row79/».row.f = formula79 from bell79_formula) ▸ «row79/».runs_nomm lib gul t hx

theorem row80_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row80/».row.k x) :
    minkR lib gul t x formula80 = nommG lib gul t x «row80/».nomm :=
  (show store.env «row80/».row.f = formula80 from bell80_formula) ▸ «row80/».runs_nomm lib gul t hx

theorem row81_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row81/».row.k x) :
    minkR lib gul t x formula81 = nommG lib gul t x «row81/».nomm :=
  (show store.env «row81/».row.f = formula81 from bell81_formula) ▸ «row81/».runs_nomm lib gul t hx

theorem row82_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row82/».row.k x) :
    minkR lib gul t x formula82 = nommG lib gul t x «row82/».nomm :=
  (show store.env «row82/».row.f = formula82 from bell82_formula) ▸ «row82/».runs_nomm lib gul t hx

theorem row83_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row83/».row.k x) :
    minkR lib gul t x formula83 = nommG lib gul t x «row83/».nomm :=
  (show store.env «row83/».row.f = formula83 from bell83_formula) ▸ «row83/».runs_nomm lib gul t hx

theorem row84_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row84/».row.k x) :
    minkR lib gul t x formula84 = nommG lib gul t x «row84/».nomm :=
  (show store.env «row84/».row.f = formula84 from bell84_formula) ▸ «row84/».runs_nomm lib gul t hx

theorem row85_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row85/».row.k x) :
    minkR lib gul t x formula85 = nommG lib gul t x «row85/».nomm :=
  (show store.env «row85/».row.f = formula85 from bell85_formula) ▸ «row85/».runs_nomm lib gul t hx

theorem row86_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row86/».row.k x) :
    minkR lib gul t x formula86 = nommG lib gul t x «row86/».nomm :=
  (show store.env «row86/».row.f = formula86 from bell86_formula) ▸ «row86/».runs_nomm lib gul t hx

theorem row87_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row87/».row.k x) :
    minkR lib gul t x formula87 = nommG lib gul t x «row87/».nomm :=
  (show store.env «row87/».row.f = formula87 from bell87_formula) ▸ «row87/».runs_nomm lib gul t hx

theorem row88_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row88/».row.k x) :
    minkR lib gul t x formula88 = nommG lib gul t x «row88/».nomm :=
  (show store.env «row88/».row.f = formula88 from bell88_formula) ▸ «row88/».runs_nomm lib gul t hx

theorem row89_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row89/».row.k x) :
    minkR lib gul t x formula89 = nommG lib gul t x «row89/».nomm :=
  (show store.env «row89/».row.f = formula89 from bell89_formula) ▸ «row89/».runs_nomm lib gul t hx

theorem row137_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row137/».row.k x) :
    minkR lib gul t x formula137 = nommG lib gul t x «row137/».nomm :=
  (show store.env «row137/».row.f = formula137 from bell137_formula) ▸ «row137/».runs_nomm lib gul t hx

theorem row138_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row138/».row.k x) :
    minkR lib gul t x formula138 = nommG lib gul t x «row138/».nomm :=
  (show store.env «row138/».row.f = formula138 from bell138_formula) ▸ «row138/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh7f26add8a1c3 (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 702) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x786))))) Pill.comp.hbc3df32630ef)) = formula0 := rfl
theorem formula1_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x788 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula1 := rfl
theorem formula85_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula85 := rfl
theorem formula89_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula89 := rfl
theorem formula2_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x788 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula2 := rfl
theorem formula88_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula88 := rfl
theorem formula3_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x788 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula3 := rfl
theorem formula87_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula87 := rfl
theorem formula4_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x788 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula4 := rfl
theorem formula86_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula86 := rfl
theorem formula5_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x788 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula5 := rfl
theorem formula84_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula84 := rfl
theorem formula6_fold : (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 702) (C (A 0) (A 3)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) x789))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula6 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 8) (C (C (A 7) x790) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula7 := rfl
theorem formula83_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula83 := rfl
theorem formula8_fold : (C (A 8) (C (C Pill.nh343050fe9d47 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 5628) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 187) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef)) = formula8 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x791) (C (A 8) x793)))))) = formula9 := rfl
theorem formula10_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x794)) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x795)) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x796))))) = formula12 := rfl
theorem formula13_fold : (C (A 6) x805) = formula13 := rfl
theorem formula79_fold : (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)) = formula79 := rfl
theorem formula80_fold : (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)) = formula80 := rfl
theorem formula81_fold : (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hb7de75ab941a)))) (C (A 0) (A 2)))))))) = formula81 := rfl
theorem formula82_fold : (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 31)))) (C (A 9) x797))) = formula82 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 9) (C (A 719530) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 179883) (C (A 0) (A 63)))) Pill.nh2e8118b801e4)))))) (C (A 0) (A 2)))))))) = formula14 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 179883) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x806))))) (C (A 0) (A 2)))))))))) = formula15 := rfl
theorem formula16_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x815)))) = formula16 := rfl
theorem formula17_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x816))))))) = formula17 := rfl
theorem formula18_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x817)))))))))) = formula18 := rfl
theorem formula19_fold : (C (A 6) x819) = formula19 := rfl
theorem formula20_fold : (C (A 6) x820) = formula20 := rfl
theorem formula21_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 119)) Pill.comp.h6888b5ca7474))) = formula21 := rfl
theorem formula22_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 Pill.comp.h60a44511611d))))) = formula22 := rfl
theorem formula23_fold : (C (A 6) x823) = formula23 := rfl
theorem formula24_fold : (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 522238))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x824)) = formula24 := rfl
theorem formula25_fold : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x825))))) (C (A 0) (A 2)))))))) = formula25 := rfl
theorem formula26_fold : (C (A 8) x828) = formula26 := rfl
theorem formula27_fold : Pill.safe_nomm.battery = formula27 := rfl
theorem formula28_fold : Pill.safe_fol_fol.battery = formula28 := rfl
theorem formula29_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x831) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula29 := rfl
theorem formula30_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x832) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula30 := rfl
theorem formula31_fold : (C (A 6) x835) = formula31 := rfl
theorem formula32_fold : (C (A 8) x839) = formula32 := rfl
theorem formula33_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0)))))) = formula33 := rfl
theorem formula34_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 192471) (C (A 0) (A 63)))) Pill.comp.h33e37faac32a)) Pill.comp.h0a0706207be3)) = formula34 := rfl
theorem formula35_fold : (C (A 8) x841) = formula35 := rfl
theorem formula36_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6))))) = formula36 := rfl
theorem formula37_fold : (C (A 6) x844) = formula37 := rfl
theorem formula38_fold : (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c)) x845)) = formula38 := rfl
theorem formula39_fold : Pill.comp.h9ab32923b670 = formula39 := rfl
theorem formula40_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 60)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 33554431)))) Pill.comp.h2ea7983ea251)) (C (A 6) x846)))))) = formula40 := rfl
theorem formula41_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) x848)))) = formula41 := rfl
theorem formula42_fold : (C (A 8) x849) = formula42 := rfl
theorem formula43_fold : x850 = formula43 := rfl
theorem formula44_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x854)) = formula44 := rfl
theorem formula45_fold : Pill.comp.hcc611df5b68e = formula45 := rfl
theorem formula46_fold : (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 8191)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 8191)))) Pill.comp.ha96cc1666cc0))))) = formula46 := rfl
theorem formula47_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 252)))) x860)) = formula47 := rfl
theorem formula48_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 8) x861) (C (A 8) (C x862 Pill.comp.h7fe5d2252a44))))))) = formula48 := rfl
theorem formula49_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1494) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) Pill.comp.h0a0706207be3)) = formula49 := rfl
theorem formula50_fold : (C (A 8) x864) = formula50 := rfl
theorem formula51_fold : (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (A 1) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C Pill.nhed2e9afe1c92 (C (A 6) x874)))))))))) = formula51 := rfl
theorem formula75_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) x871)))) = formula75 := rfl
theorem formula52_fold : (C (A 6) x876) = formula52 := rfl
theorem formula53_fold : (C (A 6) x317) = formula53 := rfl
theorem formula54_fold : (C (A 6) x880) = formula54 := rfl
theorem formula55_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x884)) = formula55 := rfl
theorem formula56_fold : (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))))))))) x891)) = formula56 := rfl
theorem formula73_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 6) x885) (C (A 6) x890)))))) = formula73 := rfl
theorem formula57_fold : (C (A 8) (C (C (A 9) (C (A 11182) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2)))))))) = formula57 := rfl
theorem formula58_fold : (C (A 6) (C (C (A 6) x893) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x894)))))))))) = formula58 := rfl
theorem formula59_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula59 := rfl
theorem formula60_fold : (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x895)))) = formula60 := rfl
theorem formula61_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula61 := rfl
theorem formula62_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x898))) = formula62 := rfl
theorem formula63_fold : (C (A 6) x901) = formula63 := rfl
theorem formula64_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x901)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula64 := rfl
theorem formula65_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x903) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x904) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh58352b1598d8))))))))))))) = formula65 := rfl
theorem formula130_fold : (C (A 6) x902) = formula130 := rfl
theorem formula66_fold : (C (A 8) x906) = formula66 := rfl
theorem formula67_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 44987) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x907)) = formula67 := rfl
theorem formula68_fold : (C (A 8) x915) = formula68 := rfl
theorem formula133_fold : (C (A 8) x911) = formula133 := rfl
theorem formula69_fold : x916 = formula69 := rfl
theorem formula70_fold : (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x929))) = formula70 := rfl
theorem formula71_fold : (C (A 6) x919) = formula71 := rfl
theorem formula72_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (C (A 1936287860) (A 0))) Pill.comp.h6888b5ca7474))) = formula72 := rfl
theorem formula135_fold : (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) = formula135 := rfl
theorem formula136_fold : (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x488)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula136 := rfl
theorem formula2_canon : formula2 = formula1 := rfl
theorem formula3_canon : formula3 = formula1 := rfl
theorem formula4_canon : formula4 = formula1 := rfl
theorem formula5_canon : formula5 = formula1 := rfl
theorem formula64_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) formula63) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula64 := rfl

end Gen.RunShape
end Link
end Formalization
