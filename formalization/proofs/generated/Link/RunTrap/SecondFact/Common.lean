import proofs.generated.Link.RunTrap.FirstFact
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
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompLazyRun
import proofs.Link.Compile.Callee
import proofs.Link.Molds.Lazy
import proofs.Link.Restated.Comp
import proofs.Model.Ska.CompLazyArms
import proofs.Link.Run.CopyLazy
import proofs.Link.Run.SpinDrop
import proofs.Link.Molds.PoleList
import proofs.Link.Restated.Bits
import proofs.Link.Restated.Enc
import proofs.Link.Run.ForkNeed
import proofs.Link.Run.FromSure
import proofs.Link.Run.Gates
import proofs.Model.Ska.CompDirectM
import proofs.Model.Ska.RunShape
import proofs.Link.Molds.Soft
import proofs.Model.Ska.SofModel
import proofs.Link.Support.Once
import proofs.Model.Ska.FolLoop
import proofs.Link.Support.SfForm
import proofs.Model.Ska.SccLoopSoft
import proofs.Link.Run.AllIn
import proofs.Link.Run.SoftSplit
import proofs.Link.Support.SfForm
import proofs.Link.Library.SpinArm
import proofs.Link.Run.SpinSplit
import proofs.Link.Molds.Bell
import proofs.Link.Hoon.TreapMap
import proofs.Link.Molds.Goal
import proofs.Link.Molds.Nomm
import proofs.Link.Molds.Sock
import proofs.Link.Molds.Jmp
import proofs.Link.Run.SoftFrom
import proofs.Model.Ska.SoundFar
import proofs.Link.Run.SoundFar
import proofs.Link.Support.OnceSoundFar
import proofs.Link.Molds.CodeTab
import proofs.Link.Library.LookSet
import proofs.Model.Ska.CompRunLC
import proofs.Sound.Analysis.EvalFin
import proofs.Link.Support.OnceHave
import proofs.Link.Analysis.EvalFin
import proofs.Link.Library.FoldDark
import proofs.Link.Run.SplitInto
import proofs.Link.Run.IntoNeed
import proofs.Link.Restated.AliasLink
import proofs.Model.Ska.CompLeap
import proofs.Link.Run.SoftInto
import proofs.Link.Run.Past
import proofs.Link.Restated.JabLens
import proofs.Link.Run.KernNeed
import proofs.Link.Molds.Op
import proofs.Link.Run.WalkGates
import proofs.Link.Run.WalkLazy
import proofs.Link.Support.HgForm
import proofs.Link.Molds.EachImm
import proofs.Link.Run.CrashNeed
import proofs.Link.Run.LerfOk
import proofs.Link.Run.MedeArm
import proofs.Model.Ska.MedeSpec
import proofs.Link.Molds.Inter1
import proofs.Link.Run.Meet
import proofs.Link.Run.LazeWant
import proofs.Link.Support.OnceLay
import proofs.Link.Run.LerfArm
import proofs.Link.Run.Sect
import proofs.Link.Support.OnceCellSound

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-sure/$ s7/need/$ s7/lazy-way/$ s15/set/$/^0/$#4 s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-ent-if/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/hinted/$ s6/need-soft/$ s6/none-equivalent/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-name/$@door-form s6/comp/$/soft-bond/$ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$ s6/comp/$/sound/$@with-code s6/need-to-ordered/$ s6/comp/$/past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$@with-code s6/comp/$/soft-make/$@door-form s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$ s6/comp/$/into-need/$/^0/$ s6/comp/$/into-need/$ s6/comp/$/into-sure/$/^0/$ s6/comp/$/into-sure/$ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$ s6/comp/$/proxy/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$#1 s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/walk-lazy/$#3 s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/walk-lazy/$#2 s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/look-ord/$ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/walk-lazy/$#4 s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ s6/comp/$/cell-sound/$ s6/comp/$/run/$/^0/$@both-n0 s6/comp/$/run/$/^0/$@nary-n0 s6/comp/$/run/$/^0/$@mono-n0 s6/comp/$/run/$/^0/$@both-n7 s6/comp/$/run/$/^0/$@nary-n7 s6/comp/$/run/$/^0/$@mono-n7 s6/comp/$/run/$/^0/$@both-cons s6/comp/$/run/$/^0/$@nary-cons s6/comp/$/run/$/^0/$@mono-cons s6/comp/$/run/$/^0/$@both-n10 s6/comp/$/run/$/^0/$@nary-n10 s6/comp/$/run/$/^0/$@mono-n10 s6/comp/$/run/$/^0/$@both-hint-dynamic s6/comp/$/run/$/^0/$@nary-hint-dynamic s6/comp/$/run/$/^0/$@mono-hint-dynamic s6/comp/$/run/$/^0/$@both-n12 s6/comp/$/run/$/^0/$@nary-n12 s6/comp/$/run/$/^0/$@mono-n12 s6/comp/$/run/$/^0/$@both-n4 s6/comp/$/run/$/^0/$@nary-n4 s6/comp/$/run/$/^0/$@mono-n4 s6/comp/$/run/$/^0/$@both-n1 s6/comp/$/run/$/^0/$@nary-n1 s6/comp/$/run/$/^0/$@mono-n1 s6/comp/$/run/$/^0/$@both-n3 s6/comp/$/run/$/^0/$@nary-n3 s6/comp/$/run/$/^0/$@both-n5-pick s6/comp/$/run/$/^0/$@both-n5-done s6/comp/$/run/$/^0/$@both-n5-next s6/comp/$/run/$/^0/$@both-n5 s6/comp/$/run/$/^0/$@nary-n5 s6/comp/$/run/$/^0/$@both-hint-static s6/comp/$/run/$/^0/$@nary-hint-static s6/comp/$/run/$/^0/$@mono-hint-static s6/comp/$/run/$/^0/$@both-call-indirect s6/comp/$/run/$/^0/$@nary-call-indirect s6/comp/$/run/$/^0/$@both-mean-const s6/comp/$/run/$/^0/$@nary-mean-const s6/comp/$/run/$/^0/$@nary-mean-open s6/comp/$/run/$/^0/$@nary-mean s6/comp/$/run/$/^0/$@both-n6-simple s6/comp/$/run/$/^0/$@both-n6 s6/comp/$/run/$/^0/$@nary-n6 s6/comp/$/run/$/^0/$@both-call-pure s6/comp/$/run/$/^0/$@nary-call-pure s6/comp/$/run/$/^0/$@mono-call-pure s6/comp/$/run/$/^0/$@mono-n6 s6/comp/$/run/$/^0/$@mono-n3 s6/comp/$/run/$/^0/$@mono-n5 s6/comp/$/run/$/^0/$@mono-call-indirect s6/comp/$/run/$/^0/$@mono-mean-const s6/comp/$/run/$/^0/$@mono-mean-open s6/comp/$/run/$/^0/$@nary-call-next-nil-noring s6/comp/$/run/$/^0/$@nary-call-next-nil-ring s6/comp/$/run/$/^0/$@nary-call-next-atom s6/comp/$/run/$/^0/$@nary-call-next-cell s6/comp/$/run/$/^0/$@nary-call-done-nil-noring s6/comp/$/run/$/^0/$@nary-call-done-nil-ring s6/comp/$/run/$/^0/$@nary-call-pick-nil-noring s6/comp/$/run/$/^0/$@nary-call-pick-nil-ring s6/comp/$/run/$/^0/$@nary-call-done-atom s6/comp/$/run/$/^0/$@nary-call-done-cell s6/comp/$/run/$/^0/$@nary-call-pick-atom s6/comp/$/run/$/^0/$@nary-call-pick-cell s6/comp/$/run/$/^0/$@nary-n2 s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/run/$/^0/$@mono-call-done-nil-noring s6/comp/$/run/$/^0/$@mono-call-done-nil-ring s6/comp/$/run/$/^0/$@mono-call-done-atom s6/comp/$/run/$/^0/$@mono-call-done-cell s6/comp/$/run/$/^0/$@mono-call-pick-nil-noring s6/comp/$/run/$/^0/$@mono-call-pick-nil-ring s6/comp/$/run/$/^0/$@mono-call-pick-atom s6/comp/$/run/$/^0/$@mono-call-pick-cell s6/comp/$/run/$/^0/$@mono-call-next-nil-noring s6/comp/$/run/$/^0/$@mono-call-next-nil-ring s6/comp/$/run/$/^0/$@mono-call-next-atom s6/comp/$/run/$/^0/$@mono-call-next-cell s6/comp/$/run/$/^0/$@mono-call s6/comp/$/run/$/^0/$@mono-trap s6/comp/$/run/$@mono.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RunTrap
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row89_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row89/».row.k x) :
    minkR lib gul t x formula89 = nommG lib gul t x «row89/».nomm :=
  (show store.env «row89/».row.f = formula89 from bell89_formula) ▸ «row89/».runs_nomm lib gul t hx

theorem row90_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row90/».row.k x) :
    minkR lib gul t x formula90 = nommG lib gul t x «row90/».nomm :=
  (show store.env «row90/».row.f = formula90 from bell90_formula) ▸ «row90/».runs_nomm lib gul t hx

theorem row94_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row94/».row.k x) :
    minkR lib gul t x formula94 = nommG lib gul t x «row94/».nomm :=
  (show store.env «row94/».row.f = formula94 from bell94_formula) ▸ «row94/».runs_nomm lib gul t hx

theorem row95_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row95/».row.k x) :
    minkR lib gul t x formula95 = nommG lib gul t x «row95/».nomm :=
  (show store.env «row95/».row.f = formula95 from bell95_formula) ▸ «row95/».runs_nomm lib gul t hx

theorem row96_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row96/».row.k x) :
    minkR lib gul t x formula96 = nommG lib gul t x «row96/».nomm :=
  (show store.env «row96/».row.f = formula96 from bell96_formula) ▸ «row96/».runs_nomm lib gul t hx

theorem row97_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row97/».row.k x) :
    minkR lib gul t x formula97 = nommG lib gul t x «row97/».nomm :=
  (show store.env «row97/».row.f = formula97 from bell97_formula) ▸ «row97/».runs_nomm lib gul t hx

theorem row98_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row98/».row.k x) :
    minkR lib gul t x formula98 = nommG lib gul t x «row98/».nomm :=
  (show store.env «row98/».row.f = formula98 from bell98_formula) ▸ «row98/».runs_nomm lib gul t hx

theorem row99_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row99/».row.k x) :
    minkR lib gul t x formula99 = nommG lib gul t x «row99/».nomm :=
  (show store.env «row99/».row.f = formula99 from bell99_formula) ▸ «row99/».runs_nomm lib gul t hx

theorem row100_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row100/».row.k x) :
    minkR lib gul t x formula100 = nommG lib gul t x «row100/».nomm :=
  (show store.env «row100/».row.f = formula100 from bell100_formula) ▸ «row100/».runs_nomm lib gul t hx

theorem row101_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row101/».row.k x) :
    minkR lib gul t x formula101 = nommG lib gul t x «row101/».nomm :=
  (show store.env «row101/».row.f = formula101 from bell101_formula) ▸ «row101/».runs_nomm lib gul t hx

theorem row102_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row102/».row.k x) :
    minkR lib gul t x formula102 = nommG lib gul t x «row102/».nomm :=
  (show store.env «row102/».row.f = formula102 from bell102_formula) ▸ «row102/».runs_nomm lib gul t hx

theorem row141_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row141/».row.k x) :
    minkR lib gul t x formula141 = nommG lib gul t x «row141/».nomm :=
  (show store.env «row141/».row.f = formula141 from bell141_formula) ▸ «row141/».runs_nomm lib gul t hx

theorem row151_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row151/».row.k x) :
    minkR lib gul t x formula151 = nommG lib gul t x «row151/».nomm :=
  (show store.env «row151/».row.f = formula151 from bell151_formula) ▸ «row151/».runs_nomm lib gul t hx

theorem row184_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row184/».row.k x) :
    minkR lib gul t x formula184 = nommG lib gul t x «row184/».nomm :=
  (show store.env «row184/».row.f = formula184 from bell184_formula) ▸ «row184/».runs_nomm lib gul t hx

theorem row185_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row185/».row.k x) :
    minkR lib gul t x formula185 = nommG lib gul t x «row185/».nomm :=
  (show store.env «row185/».row.f = formula185 from bell185_formula) ▸ «row185/».runs_nomm lib gul t hx

theorem row204_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row204/».row.k x) :
    minkR lib gul t x formula204 = nommG lib gul t x «row204/».nomm :=
  (show store.env «row204/».row.f = formula204 from bell204_formula) ▸ «row204/».runs_nomm lib gul t hx

theorem row209_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row209/».row.k x) :
    minkR lib gul t x formula209 = nommG lib gul t x «row209/».nomm :=
  (show store.env «row209/».row.f = formula209 from bell209_formula) ▸ «row209/».runs_nomm lib gul t hx

theorem row211_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row211/».row.k x) :
    minkR lib gul t x formula211 = nommG lib gul t x «row211/».nomm :=
  (show store.env «row211/».row.f = formula211 from bell211_formula) ▸ «row211/».runs_nomm lib gul t hx

theorem row212_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row212/».row.k x) :
    minkR lib gul t x formula212 = nommG lib gul t x «row212/».nomm :=
  (show store.env «row212/».row.f = formula212 from bell212_formula) ▸ «row212/».runs_nomm lib gul t hx

theorem row219_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row219/».row.k x) :
    minkR lib gul t x formula219 = nommG lib gul t x «row219/».nomm :=
  (show store.env «row219/».row.f = formula219 from bell219_formula) ▸ «row219/».runs_nomm lib gul t hx

theorem row221_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row221/».row.k x) :
    minkR lib gul t x formula221 = nommG lib gul t x «row221/».nomm :=
  (show store.env «row221/».row.f = formula221 from bell221_formula) ▸ «row221/».runs_nomm lib gul t hx

theorem row223_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row223/».row.k x) :
    minkR lib gul t x formula223 = nommG lib gul t x «row223/».nomm :=
  (show store.env «row223/».row.f = formula223 from bell223_formula) ▸ «row223/».runs_nomm lib gul t hx

theorem row224_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row224/».row.k x) :
    minkR lib gul t x formula224 = nommG lib gul t x «row224/».nomm :=
  (show store.env «row224/».row.f = formula224 from bell224_formula) ▸ «row224/».runs_nomm lib gul t hx

theorem row227_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x formula227 = nommG lib gul t x «row227/».nomm :=
  (show store.env «row227/».row.f = formula227 from bell227_formula) ▸ «row227/».runs_nomm lib gul t hx

theorem row228_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row228/».row.k x) :
    minkR lib gul t x formula228 = nommG lib gul t x «row228/».nomm :=
  (show store.env «row228/».row.f = formula228 from bell228_formula) ▸ «row228/».runs_nomm lib gul t hx

theorem row241_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row241/».row.k x) :
    minkR lib gul t x formula241 = nommG lib gul t x «row241/».nomm :=
  (show store.env «row241/».row.f = formula241 from bell241_formula) ▸ «row241/».runs_nomm lib gul t hx

theorem row249_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row249/».row.k x) :
    minkR lib gul t x formula249 = nommG lib gul t x «row249/».nomm :=
  (show store.env «row249/».row.f = formula249 from bell249_formula) ▸ «row249/».runs_nomm lib gul t hx

theorem row251_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row251/».row.k x) :
    minkR lib gul t x formula251 = nommG lib gul t x «row251/».nomm :=
  (show store.env «row251/».row.f = formula251 from bell251_formula) ▸ «row251/».runs_nomm lib gul t hx

theorem row252_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row252/».row.k x) :
    minkR lib gul t x formula252 = nommG lib gul t x «row252/».nomm :=
  (show store.env «row252/».row.f = formula252 from bell252_formula) ▸ «row252/».runs_nomm lib gul t hx

theorem row268_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row268/».row.k x) :
    minkR lib gul t x formula268 = nommG lib gul t x «row268/».nomm :=
  (show store.env «row268/».row.f = formula268 from bell268_formula) ▸ «row268/».runs_nomm lib gul t hx

theorem row279_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row279/».row.k x) :
    minkR lib gul t x formula279 = nommG lib gul t x «row279/».nomm :=
  (show store.env «row279/».row.f = formula279 from bell279_formula) ▸ «row279/».runs_nomm lib gul t hx

theorem row280_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row280/».row.k x) :
    minkR lib gul t x formula280 = nommG lib gul t x «row280/».nomm :=
  (show store.env «row280/».row.f = formula280 from bell280_formula) ▸ «row280/».runs_nomm lib gul t hx

theorem row293_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row293/».row.k x) :
    minkR lib gul t x formula293 = nommG lib gul t x «row293/».nomm :=
  (show store.env «row293/».row.f = formula293 from bell293_formula) ▸ «row293/».runs_nomm lib gul t hx

theorem row298_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row298/».row.k x) :
    minkR lib gul t x formula298 = nommG lib gul t x «row298/».nomm :=
  (show store.env «row298/».row.f = formula298 from bell298_formula) ▸ «row298/».runs_nomm lib gul t hx

theorem row301_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row301/».row.k x) :
    minkR lib gul t x formula301 = nommG lib gul t x «row301/».nomm :=
  (show store.env «row301/».row.f = formula301 from bell301_formula) ▸ «row301/».runs_nomm lib gul t hx

theorem row303_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row303/».row.k x) :
    minkR lib gul t x formula303 = nommG lib gul t x «row303/».nomm :=
  (show store.env «row303/».row.f = formula303 from bell303_formula) ▸ «row303/».runs_nomm lib gul t hx

theorem row308_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row308/».row.k x) :
    minkR lib gul t x formula308 = nommG lib gul t x «row308/».nomm :=
  (show store.env «row308/».row.f = formula308 from bell308_formula) ▸ «row308/».runs_nomm lib gul t hx

theorem row309_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row309/».row.k x) :
    minkR lib gul t x formula309 = nommG lib gul t x «row309/».nomm :=
  (show store.env «row309/».row.f = formula309 from bell309_formula) ▸ «row309/».runs_nomm lib gul t hx

theorem row316_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row316/».row.k x) :
    minkR lib gul t x formula316 = nommG lib gul t x «row316/».nomm :=
  (show store.env «row316/».row.f = formula316 from bell316_formula) ▸ «row316/».runs_nomm lib gul t hx

theorem row319_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x formula319 = nommG lib gul t x «row319/».nomm :=
  (show store.env «row319/».row.f = formula319 from bell319_formula) ▸ «row319/».runs_nomm lib gul t hx

theorem row321_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row321/».row.k x) :
    minkR lib gul t x formula321 = nommG lib gul t x «row321/».nomm :=
  (show store.env «row321/».row.f = formula321 from bell321_formula) ▸ «row321/».runs_nomm lib gul t hx

theorem row326_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row326/».row.k x) :
    minkR lib gul t x formula326 = nommG lib gul t x «row326/».nomm :=
  (show store.env «row326/».row.f = formula326 from bell326_formula) ▸ «row326/».runs_nomm lib gul t hx

theorem row329_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row329/».row.k x) :
    minkR lib gul t x formula329 = nommG lib gul t x «row329/».nomm :=
  (show store.env «row329/».row.f = formula329 from bell329_formula) ▸ «row329/».runs_nomm lib gul t hx

theorem row330_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row330/».row.k x) :
    minkR lib gul t x formula330 = nommG lib gul t x «row330/».nomm :=
  (show store.env «row330/».row.f = formula330 from bell330_formula) ▸ «row330/».runs_nomm lib gul t hx

theorem row331_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row331/».row.k x) :
    minkR lib gul t x formula331 = nommG lib gul t x «row331/».nomm :=
  (show store.env «row331/».row.f = formula331 from bell331_formula) ▸ «row331/».runs_nomm lib gul t hx

theorem row332_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row332/».row.k x) :
    minkR lib gul t x formula332 = nommG lib gul t x «row332/».nomm :=
  (show store.env «row332/».row.f = formula332 from bell332_formula) ▸ «row332/».runs_nomm lib gul t hx

theorem row333_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row333/».row.k x) :
    minkR lib gul t x formula333 = nommG lib gul t x «row333/».nomm :=
  (show store.env «row333/».row.f = formula333 from bell333_formula) ▸ «row333/».runs_nomm lib gul t hx

theorem row334_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row334/».row.k x) :
    minkR lib gul t x formula334 = nommG lib gul t x «row334/».nomm :=
  (show store.env «row334/».row.f = formula334 from bell334_formula) ▸ «row334/».runs_nomm lib gul t hx

theorem row340_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row340/».row.k x) :
    minkR lib gul t x formula340 = nommG lib gul t x «row340/».nomm :=
  (show store.env «row340/».row.f = formula340 from bell340_formula) ▸ «row340/».runs_nomm lib gul t hx

theorem row341_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row341/».row.k x) :
    minkR lib gul t x formula341 = nommG lib gul t x «row341/».nomm :=
  (show store.env «row341/».row.f = formula341 from bell341_formula) ▸ «row341/».runs_nomm lib gul t hx

theorem row342_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row342/».row.k x) :
    minkR lib gul t x formula342 = nommG lib gul t x «row342/».nomm :=
  (show store.env «row342/».row.f = formula342 from bell342_formula) ▸ «row342/».runs_nomm lib gul t hx

theorem row349_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row349/».row.k x) :
    minkR lib gul t x formula349 = nommG lib gul t x «row349/».nomm :=
  (show store.env «row349/».row.f = formula349 from bell349_formula) ▸ «row349/».runs_nomm lib gul t hx

theorem row350_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row350/».row.k x) :
    minkR lib gul t x formula350 = nommG lib gul t x «row350/».nomm :=
  (show store.env «row350/».row.f = formula350 from bell350_formula) ▸ «row350/».runs_nomm lib gul t hx

theorem row353_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row353/».row.k x) :
    minkR lib gul t x formula353 = nommG lib gul t x «row353/».nomm :=
  (show store.env «row353/».row.f = formula353 from bell353_formula) ▸ «row353/».runs_nomm lib gul t hx

theorem row354_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row354/».row.k x) :
    minkR lib gul t x formula354 = nommG lib gul t x «row354/».nomm :=
  (show store.env «row354/».row.f = formula354 from bell354_formula) ▸ «row354/».runs_nomm lib gul t hx

theorem row364_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row364/».row.k x) :
    minkR lib gul t x formula364 = nommG lib gul t x «row364/».nomm :=
  (show store.env «row364/».row.f = formula364 from bell364_formula) ▸ «row364/».runs_nomm lib gul t hx

theorem row367_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row367/».row.k x) :
    minkR lib gul t x formula367 = nommG lib gul t x «row367/».nomm :=
  (show store.env «row367/».row.f = formula367 from bell367_formula) ▸ «row367/».runs_nomm lib gul t hx

theorem row377_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row377/».row.k x) :
    minkR lib gul t x formula377 = nommG lib gul t x «row377/».nomm :=
  (show store.env «row377/».row.f = formula377 from bell377_formula) ▸ «row377/».runs_nomm lib gul t hx

theorem row381_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row381/».row.k x) :
    minkR lib gul t x formula381 = nommG lib gul t x «row381/».nomm :=
  (show store.env «row381/».row.f = formula381 from bell381_formula) ▸ «row381/».runs_nomm lib gul t hx

theorem row385_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row385/».row.k x) :
    minkR lib gul t x formula385 = nommG lib gul t x «row385/».nomm :=
  (show store.env «row385/».row.f = formula385 from bell385_formula) ▸ «row385/».runs_nomm lib gul t hx

theorem row386_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row386/».row.k x) :
    minkR lib gul t x formula386 = nommG lib gul t x «row386/».nomm :=
  (show store.env «row386/».row.f = formula386 from bell386_formula) ▸ «row386/».runs_nomm lib gul t hx

theorem row395_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row395/».row.k x) :
    minkR lib gul t x formula395 = nommG lib gul t x «row395/».nomm :=
  (show store.env «row395/».row.f = formula395 from bell395_formula) ▸ «row395/».runs_nomm lib gul t hx

theorem row420_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row420/».row.k x) :
    minkR lib gul t x formula420 = nommG lib gul t x «row420/».nomm :=
  (show store.env «row420/».row.f = formula420 from bell420_formula) ▸ «row420/».runs_nomm lib gul t hx

theorem row423_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row423/».row.k x) :
    minkR lib gul t x formula423 = nommG lib gul t x «row423/».nomm :=
  (show store.env «row423/».row.f = formula423 from bell423_formula) ▸ «row423/».runs_nomm lib gul t hx

theorem row426_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row426/».row.k x) :
    minkR lib gul t x formula426 = nommG lib gul t x «row426/».nomm :=
  (show store.env «row426/».row.f = formula426 from bell426_formula) ▸ «row426/».runs_nomm lib gul t hx

theorem row430_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row430/».row.k x) :
    minkR lib gul t x formula430 = nommG lib gul t x «row430/».nomm :=
  (show store.env «row430/».row.f = formula430 from bell430_formula) ▸ «row430/».runs_nomm lib gul t hx

theorem row431_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row431/».row.k x) :
    minkR lib gul t x formula431 = nommG lib gul t x «row431/».nomm :=
  (show store.env «row431/».row.f = formula431 from bell431_formula) ▸ «row431/».runs_nomm lib gul t hx

theorem row432_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row432/».row.k x) :
    minkR lib gul t x formula432 = nommG lib gul t x «row432/».nomm :=
  (show store.env «row432/».row.f = formula432 from bell432_formula) ▸ «row432/».runs_nomm lib gul t hx

theorem row437_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row437/».row.k x) :
    minkR lib gul t x formula437 = nommG lib gul t x «row437/».nomm :=
  (show store.env «row437/».row.f = formula437 from bell437_formula) ▸ «row437/».runs_nomm lib gul t hx

theorem row441_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row441/».row.k x) :
    minkR lib gul t x formula441 = nommG lib gul t x «row441/».nomm :=
  (show store.env «row441/».row.f = formula441 from bell441_formula) ▸ «row441/».runs_nomm lib gul t hx

theorem row493_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row493/».row.k x) :
    minkR lib gul t x formula493 = nommG lib gul t x «row493/».nomm :=
  (show store.env «row493/».row.f = formula493 from bell493_formula) ▸ «row493/».runs_nomm lib gul t hx

theorem row504_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row504/».row.k x) :
    minkR lib gul t x formula504 = nommG lib gul t x «row504/».nomm :=
  (show store.env «row504/».row.f = formula504 from bell504_formula) ▸ «row504/».runs_nomm lib gul t hx

theorem row512_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row512/».row.k x) :
    minkR lib gul t x formula512 = nommG lib gul t x «row512/».nomm :=
  (show store.env «row512/».row.f = formula512 from bell512_formula) ▸ «row512/».runs_nomm lib gul t hx

theorem row543_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row543/».row.k x) :
    minkR lib gul t x formula543 = nommG lib gul t x «row543/».nomm :=
  (show store.env «row543/».row.f = formula543 from bell543_formula) ▸ «row543/».runs_nomm lib gul t hx

theorem row544_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row544/».row.k x) :
    minkR lib gul t x formula544 = nommG lib gul t x «row544/».nomm :=
  (show store.env «row544/».row.f = formula544 from bell544_formula) ▸ «row544/».runs_nomm lib gul t hx

theorem formula0_fold : Pill.comp.add_ops.battery = formula0 := rfl
theorem formula1_fold : Pill.comp.emir.battery = formula1 := rfl
theorem formula2_fold : Pill.comp.emit.battery = formula2 := rfl
theorem formula3_fold : Pill.comp.bomb.battery = formula3 := rfl
theorem formula4_fold : (C (A 8) x539) = formula4 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x532) (C (C (A 0) (A 5)) (C (A 0) (A 59)))))))) = formula7 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 8) x533) x535)) = formula9 := rfl
theorem formula5_fold : (C (A 8) x543) = formula5 := rfl
theorem formula6_fold : x544 = formula6 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x549 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula16 := rfl
theorem formula181_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x548)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31)))))))) = formula181 := rfl
theorem formula182_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x527))))) = formula182 := rfl
theorem formula8_fold : (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) Pill.nh8ab6a7fef1cc)) Pill.comp.hc5808a113229))) = formula8 := rfl
theorem formula103_fold : (C (A 8) (C (C (A 8) x563) Pill.comp.hbc3df32630ef)) = formula103 := rfl
theorem formula104_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) x561)) = formula104 := rfl
theorem formula112_fold : (C (A 8) (C (C (A 8) x554) (C (C (A 0) (A 4)) (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 686) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) Pill.comp.h864c8ffaa2dc))) (C (A 0) (A 5))))))) = formula112 := rfl
theorem formula115_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 536870911)))) Pill.nh34a9b962c44f)) (C (A 6) (C (C (A 0) (A 8)) x566)))))) = formula115 := rfl
theorem formula10_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 1364) (C (A 0) (A 15)))) Pill.comp.h8db95583458a))) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1006))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) x4))) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 0) (A 4094)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) x572))) (C (A 0) (A 2)))))))))) = formula12 := rfl
theorem formula13_fold : (C (A 8) x2) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x574))))) Pill.comp.hbc3df32630ef)) = formula14 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 8) (C (C (A 7) x575) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula15 := rfl
theorem formula102_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula102 := rfl
theorem formula97_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula97 := rfl
theorem formula101_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula101 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x549 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula17 := rfl
theorem formula100_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula100 := rfl
theorem formula18_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x549 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula18 := rfl
theorem formula99_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula99 := rfl
theorem formula19_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x549 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula19 := rfl
theorem formula98_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula98 := rfl
theorem formula20_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x549 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula20 := rfl
theorem formula96_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula96 := rfl
theorem formula21_fold : (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef)) = formula22 := rfl
theorem formula23_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x579)))))))))) = formula23 := rfl
theorem formula24_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x581))) (C (A 0) (A 0))))) = formula24 := rfl
theorem formula25_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) x584)))) = formula25 := rfl
theorem formula26_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x588)))) = formula26 := rfl
theorem formula27_fold : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x588))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula27 := rfl
theorem formula28_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6))))) = formula28 := rfl
theorem formula29_fold : (C (A 7) x595) = formula29 := rfl
theorem formula30_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c)) = formula30 := rfl
theorem formula31_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23926) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 232)) (C (A 0) (A 236)))) (C (A 0) (A 2)))))))))) (C (A 7) x597))))) = formula31 := rfl
theorem formula32_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x598))))))))))) = formula32 := rfl
theorem formula33_fold : Pill.comp.must.battery = formula33 := rfl
theorem formula34_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x600)) = formula34 := rfl
theorem formula35_fold : Pill.comp.split_need.battery = formula35 := rfl
theorem formula36_fold : (C (A 6) x610) = formula36 := rfl
theorem formula37_fold : (C (A 7) x611) = formula37 := rfl
theorem formula38_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x612)) = formula38 := rfl
theorem formula39_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.hd9ff9956bb1b))) = formula39 := rfl
theorem formula95_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula95 := rfl
theorem formula40_fold : (C (A 6) x615) = formula40 := rfl
theorem formula41_fold : Pill.comp.split_sure.battery = formula41 := rfl
theorem formula42_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x619)) = formula42 := rfl
theorem formula43_fold : Pill.comp.set_tag.battery = formula43 := rfl
theorem formula44_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x620) (C (C (A 0) (A 56)) (C (A 0) (A 5))))))))))) = formula44 := rfl
theorem formula45_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x632))))) = formula45 := rfl
theorem formula46_fold : (C (A 8) Pill.comp.h62c127b521dd) = formula46 := rfl
theorem formula47_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x633))) = formula47 := rfl
theorem formula48_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) x640))))) = formula48 := rfl
theorem formula49_fold : Pill.comp.from_sure.battery = formula49 := rfl
theorem formula50_fold : (C (A 8) x641) = formula50 := rfl
theorem formula51_fold : Pill.comp.from.battery = formula51 := rfl
theorem formula52_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0)))))) = formula52 := rfl
theorem formula53_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x643))))))) = formula53 := rfl
theorem formula54_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x655))))))) = formula54 := rfl
theorem formula55_fold : (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x656 (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula55 := rfl
theorem formula56_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x657 x665)))))) = formula56 := rfl
theorem formula57_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x668)) = formula57 := rfl
theorem formula58_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula58 := rfl
theorem formula59_fold : (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x669)))) = formula59 := rfl
theorem formula60_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula60 := rfl
theorem formula61_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x672))) = formula61 := rfl
theorem formula62_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x673))))) = formula62 := rfl
theorem formula63_fold : (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) x674)) (C (A 0) (A 2))))))))) (C (A 0) (A 30)))) = formula63 := rfl
theorem formula64_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x677)))) = formula64 := rfl
theorem formula66_fold : (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (A 1) (A 1)) x688)))))) = formula66 := rfl
theorem formula94_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) (C Pill.nh9250d6a469a5 x684)))))))) = formula94 := rfl
theorem formula67_fold : (C (A 6) x690) = formula67 := rfl
theorem formula68_fold : (C (A 6) x696) = formula68 := rfl
theorem formula69_fold : (C (A 6) x699) = formula69 := rfl
theorem formula70_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x700) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula70 := rfl
theorem formula71_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x701) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula71 := rfl
theorem formula72_fold : Pill.safe_nomm.battery = formula72 := rfl
theorem formula73_fold : Pill.safe_fol_fol.battery = formula73 := rfl
theorem formula74_fold : (C (A 8) (C (C (A 0) (A 103)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x702) (C (A 7) x709))))))) = formula74 := rfl
theorem formula75_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x712)))) = formula75 := rfl
theorem formula209_fold : (C (A 8) (C x710 (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula209 := rfl
theorem formula76_fold : (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) = formula76 := rfl
theorem formula77_fold : (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30)))) = formula77 := rfl
theorem formula78_fold : Pill.comp.h339ea2e68ca4 = formula78 := rfl
theorem formula79_fold : (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) x716))) = formula79 := rfl
theorem formula80_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 31742)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C x717 x719)))))))) = formula80 := rfl
theorem formula81_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x723)) = formula81 := rfl
theorem formula82_fold : (C (A 6) x732) = formula82 := rfl
theorem formula90_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x731)))) = formula90 := rfl
theorem formula83_fold : (C (A 8) (C (C (A 9) (C (A 2731) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2)))))))) = formula83 := rfl
theorem formula84_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x734))))) = formula84 := rfl
theorem formula89_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x734))) = formula89 := rfl
theorem formula85_fold : (C (A 6) x738) = formula85 := rfl
theorem formula86_fold : (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h2f0cb91a3be6) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 116)))) (C (A 1) (A 1))))) x778))))) = formula86 := rfl
theorem formula88_fold : (C (A 6) x745) = formula88 := rfl
theorem formula130_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x767))))))))) = formula130 := rfl
theorem formula131_fold : Pill.comp.split.battery = formula131 := rfl
theorem formula132_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.h713f7478bae1))) = formula132 := rfl
theorem formula133_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 222))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) Pill.comp.h01d4c29d29bf))))) (C (A 0) (A 0))))) = formula133 := rfl
theorem formula135_fold : (C (A 8) (C (C (A 10) (C (C (A 2) (C (A 1) (C (C (A 1701736302) (A 0)) (A 0)))) (C (A 0) (A 50)))) (C (A 8) x760))) = formula135 := rfl
theorem formula136_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x741) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x742)))))))))) = formula136 := rfl
theorem formula137_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x768)) = formula137 := rfl
theorem formula138_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 228))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 6) x740)))) = formula138 := rfl
theorem formula139_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 44799) (C (A 0) (A 127)))) Pill.comp.h718d5d81c994)) x758)) (C (A 0) (A 0))))) = formula139 := rfl
theorem formula87_fold : (C (A 8) (C (C (A 1) Pill.comp.hf0530cea3fb3) (C (A 9) (C (A 5) (C (A 0) (A 1)))))) = formula87 := rfl
theorem formula412_fold : (C (A 6) (C (C (A 6) x780) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x781)))))))))) = formula412 := rfl
theorem formula428_fold : (C (A 6) x784) = formula428 := rfl
theorem formula371_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x784)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula371 := rfl
theorem formula322_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x787) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x788) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh6f949715a81b))))))))))))) = formula322 := rfl
theorem formula375_fold : (C (A 6) x786) = formula375 := rfl
theorem formula240_fold : (C (A 8) x790) = formula240 := rfl
theorem formula277_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.hee3f3036228f)) x793)) = formula277 := rfl
theorem formula344_fold : (C (A 6) x798) = formula344 := rfl
theorem formula270_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x800))) = formula270 := rfl
theorem formula146_fold : (C (A 8) x803) = formula146 := rfl
theorem formula147_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x802))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula147 := rfl
theorem formula501_fold : (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.ha96cc1666cc0))))) = formula501 := rfl
theorem formula325_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x805) (C (A 8) Pill.comp.h0751514f6fa1)))) = formula325 := rfl
theorem formula246_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x806))))) = formula246 := rfl
theorem formula378_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 0) (A 0)) Pill.comp.h91fd02383e0a))) = formula378 := rfl
theorem formula145_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x807) (C (A 0) (A 2)))))))) Pill.comp.h07c05d379bd2)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x808))))) = formula145 := rfl
theorem formula388_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x809)))))) = formula388 := rfl
theorem formula346_fold : (C (A 6) x810) = formula346 := rfl
theorem formula278_fold : (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (A 0) (A 254)) (C (A 0) (A 6))) (C (A 0) (A 16382))) (C (A 6) x815)))) = formula278 := rfl
theorem formula276_fold : (C (A 6) x816) = formula276 := rfl
theorem formula269_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x763))) = formula269 := rfl
theorem formula144_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x802))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula144 := rfl
theorem formula171_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x818)))))) = formula171 := rfl
theorem formula248_fold : (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula248 := rfl
theorem formula326_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula326 := rfl
theorem formula173_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x820))))))))) = formula173 := rfl
theorem formula265_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x830))))) = formula265 := rfl
theorem formula177_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x830)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula177 := rfl
theorem formula149_fold : (C (A 7) (C (C (A 8) x833) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1)))))) = formula149 := rfl
theorem formula320_fold : x832 = formula320 := rfl
theorem formula347_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x839))) (C (A 0) (A 0))))))))) = formula347 := rfl
theorem formula161_fold : x832 = formula161 := rfl
theorem formula166_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x849))) = formula166 := rfl
theorem formula148_fold : x832 = formula148 := rfl
theorem formula163_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x858) (C (A 0) (A 0))))))))) = formula163 := rfl
theorem formula159_fold : x832 = formula159 := rfl
theorem formula165_fold : (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x864))) = formula165 := rfl
theorem formula238_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x866))))))) = formula238 := rfl
theorem formula172_fold : (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 8) x868) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 244)))) (C (C (A 6) (C Pill.comp.ha5658211f050 x869)) (C (A 11) x873)))))))) = formula172 := rfl
theorem formula168_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x855))))) = formula168 := rfl
theorem formula503_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x874) (C (A 8) x876)))))) = formula503 := rfl
theorem formula436_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x877)) = formula436 := rfl
theorem formula257_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x878))))) = formula257 := rfl
theorem formula174_fold : (C (A 6) x881) = formula174 := rfl
theorem formula178_fold : Pill.comp.copy_tag.battery = formula178 := rfl
theorem formula170_fold : (C (A 6) x882) = formula170 := rfl
theorem formula169_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x883) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x884))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x891)))))))) = formula169 := rfl
theorem formula176_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x899))) (C (A 0) (A 0))))) = formula176 := rfl
theorem formula175_fold : (C (A 6) x906) = formula175 := rfl
theorem formula384_fold : (C (A 6) x908) = formula384 := rfl
theorem formula160_fold : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) (C (A 6) x908)) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula160 := rfl
theorem formula253_fold : (C (A 6) x917) = formula253 := rfl
theorem formula331_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2)))))))) = formula331 := rfl
theorem formula332_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x909))) = formula332 := rfl
theorem formula333_fold : (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)) = formula333 := rfl
theorem formula334_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)) = formula334 := rfl
theorem formula383_fold : (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C x918 (C (A 0) (A 2)))))))) = formula383 := rfl
theorem formula158_fold : (C (A 8) x920) = formula158 := rfl
theorem formula255_fold : (C (A 6) x922) = formula255 := rfl
theorem formula256_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x923)))))))))) = formula256 := rfl
theorem formula254_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x924))))))) = formula254 := rfl
theorem formula157_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 x929))))) = formula157 := rfl
theorem formula156_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x936)))) = formula156 := rfl
theorem formula345_fold : (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula345 := rfl
theorem formula271_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x938)))))) = formula271 := rfl
theorem formula272_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x940)))))) = formula272 := rfl
theorem formula151_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula151 := rfl
theorem formula210_fold : (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x947)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula210 := rfl
theorem formula141_fold : (C (A 9) (C (A 97710) (C (A 0) (A 511)))) = formula141 := rfl
theorem formula283_fold : (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5)))))))))) = formula283 := rfl
theorem formula284_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d))))) = formula284 := rfl
theorem formula285_fold : (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5)))))))))) = formula285 := rfl
theorem formula309_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) = formula309 := rfl
theorem formula211_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula211 := rfl
theorem formula212_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula212 := rfl
theorem formula314_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x550) Pill.comp.h50171f255803)))))) (C (A 0) (A 2)))))))) = formula314 := rfl
theorem formula227_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula227 := rfl
theorem formula329_fold : (C (A 8) (C (C (A 1) (C (A 6) x955)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula329 := rfl
theorem formula268_fold : (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x546) Pill.comp.hbc3df32630ef)) = formula268 := rfl
theorem formula341_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula341 := rfl
theorem formula342_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula342 := rfl
theorem formula343_fold : (C (A 8) (C (C (A 8) x563) Pill.comp.hbc3df32630ef)) = formula343 := rfl
theorem formula298_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula298 := rfl
theorem formula301_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula301 := rfl
theorem formula361_fold : (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) = formula361 := rfl
theorem formula365_fold : (C (A 8) x711) = formula365 := rfl
theorem formula321_fold : (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula321 := rfl
theorem formula381_fold : (C (A 6) x955) = formula381 := rfl
theorem formula385_fold : (C (A 6) (C Pill.nh90a21972b4da (C (C (A 0) (A 13)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 3))))))) = formula385 := rfl
theorem formula418_fold : (C (A 6) x525) = formula418 := rfl
theorem formula353_fold : (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))) x952))))))))) = formula353 := rfl
theorem formula421_fold : (C (C (A 1) (A 1702063986)) (C (C (A 1) (C (C (A 47) (A 0)) (C (C (A 47) (A 0)) (A 0)))) (C (A 8) x956))) = formula421 := rfl
theorem formula354_fold : (C (A 0) (A 28)) = formula354 := rfl
theorem formula437_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1))) = formula437 := rfl
theorem formula386_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula386 := rfl
theorem formula390_fold : (C (A 8) (C (C (A 0) (A 990)) (C (A 8) x965))) = formula390 := rfl
theorem formula395_fold : (C (A 6) (C (C (A 0) (A 2046)) x980)) = formula395 := rfl
theorem formula403_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x974))))) = formula403 := rfl
theorem formula404_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) x981)))))) = formula404 := rfl
theorem formula406_fold : (C (A 7) x958) = formula406 := rfl
theorem formula470_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) Pill.nhaf95c33bf956))))) = formula470 := rfl
theorem formula471_fold : (C (A 7) (C (C (A 9) (C (A 22526) (C (A 0) (A 1)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) = formula471 := rfl
theorem formula423_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula423 := rfl
theorem formula430_fold : (C (A 6) x983) = formula430 := rfl
theorem formula431_fold : (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef (C (A 6) (C Pill.nh3c8e7557d37d (C (C (A 6) (C Pill.nhbbcaca505966 x785)) (C (A 0) (A 0))))))))) = formula431 := rfl
theorem formula500_fold : (C (A 8) x984) = formula500 := rfl
theorem formula504_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4078)))) (C (C (A 0) (A 0)) (C (A 0) (A 4078))))))) (C (A 7) (C (C (A 10) (C (C (A 8174) (C (A 0) (A 5))) (C (A 0) (A 1)))) x986)))))))) = formula504 := rfl
theorem formula391_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x988))) = formula391 := rfl
theorem formula558_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 124)))) (C (A 0) (A 2)))))))) = formula558 := rfl
theorem formula442_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x991 (C (A 6) x997))))))))))) = formula442 := rfl
theorem formula512_fold : (C (A 6) (C Pill.nh83189edbb534 (C x991 (C (A 6) x997)))) = formula512 := rfl
theorem formula573_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) x54))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula573 := rfl
theorem formula543_fold : (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22527) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 1) (A 0))))))))) = formula543 := rfl
theorem formula544_fold : (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a)) = formula544 := rfl
theorem formula596_fold : (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 48893) (C (A 0) (A 1))))))) (C (A 0) (A 2)))))))))) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula596 := rfl
theorem formula17_canon : formula17 = formula16 := rfl
theorem formula18_canon : formula18 = formula16 := rfl
theorem formula19_canon : formula19 = formula16 := rfl
theorem formula20_canon : formula20 = formula16 := rfl
theorem formula27_fold_nested : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula26) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula27 := rfl
theorem formula63_fold_nested : (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula354 x674)) (C (A 0) (A 2))))))))) (C (A 0) (A 30)))) = formula63 := rfl
theorem formula83_fold_nested : (C (A 8) (C (C (A 9) (C (A 2731) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula354 (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2)))))))) = formula83 := rfl
theorem formula84_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula89)) = formula84 := rfl
theorem formula371_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) formula428) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula371 := rfl
theorem formula388_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) formula354)) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x809)))))) = formula388 := rfl
theorem formula177_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula265) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula177 := rfl
theorem formula503_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) formula354)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x874) (C (A 8) x876)))))) = formula503 := rfl
theorem formula160_fold_nested : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) formula384) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula160 := rfl
theorem formula284_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) formula354) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d))))) = formula284 := rfl
theorem formula314_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula354 (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x550) Pill.comp.h50171f255803)))))) (C (A 0) (A 2)))))))) = formula314 := rfl
theorem formula329_fold_nested : (C (A 8) (C (C (A 1) formula381) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula329 := rfl
theorem formula385_fold_nested : (C (A 6) (C Pill.nh90a21972b4da (C (C (A 0) (A 13)) (C (A 7) (C (C (A 8) (C (C (A 1) formula437) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 3))))))) = formula385 := rfl
theorem formula558_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula354 (C (A 0) (A 124)))) (C (A 0) (A 2)))))))) = formula558 := rfl
theorem formula442_fold_nested : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula512))))))) = formula442 := rfl

end Gen.RunTrap
end Link
end Formalization
