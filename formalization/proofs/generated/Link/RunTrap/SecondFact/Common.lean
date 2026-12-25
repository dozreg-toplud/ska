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

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-sure/$ s7/need/$ s7/lazy-way/$ s15/set/$/^0/$#3 s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-ent-if/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/hinted/$ s6/need-soft/$ s6/none-equivalent/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-name/$@door-form s6/comp/$/soft-bond/$ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$ s6/comp/$/sound/$@with-code s6/need-to-ordered/$ s6/comp/$/past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$@with-code s6/comp/$/soft-make/$@door-form s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$ s6/comp/$/into-need/$/^0/$ s6/comp/$/into-need/$ s6/comp/$/into-sure/$/^0/$ s6/comp/$/into-sure/$ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$ s6/comp/$/proxy/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$#1 s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/walk-lazy/$#2 s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/walk-lazy/$#4 s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/look-ord/$ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/walk-lazy/$#3 s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ s6/comp/$/run/$/^0/$@both-n0 s6/comp/$/run/$/^0/$@nary-n0 s6/comp/$/run/$/^0/$@mono-n0 s6/comp/$/run/$/^0/$@both-n7 s6/comp/$/run/$/^0/$@nary-n7 s6/comp/$/run/$/^0/$@mono-n7 s6/comp/$/run/$/^0/$@both-cons s6/comp/$/run/$/^0/$@nary-cons s6/comp/$/run/$/^0/$@mono-cons s6/comp/$/run/$/^0/$@both-n10 s6/comp/$/run/$/^0/$@nary-n10 s6/comp/$/run/$/^0/$@mono-n10 s6/comp/$/run/$/^0/$@both-hint-dynamic s6/comp/$/run/$/^0/$@nary-hint-dynamic s6/comp/$/run/$/^0/$@mono-hint-dynamic s6/comp/$/run/$/^0/$@both-n12 s6/comp/$/run/$/^0/$@nary-n12 s6/comp/$/run/$/^0/$@mono-n12 s6/comp/$/run/$/^0/$@both-n4 s6/comp/$/run/$/^0/$@nary-n4 s6/comp/$/run/$/^0/$@mono-n4 s6/comp/$/run/$/^0/$@both-n1 s6/comp/$/run/$/^0/$@nary-n1 s6/comp/$/run/$/^0/$@mono-n1 s6/comp/$/run/$/^0/$@both-n3 s6/comp/$/run/$/^0/$@nary-n3 s6/comp/$/run/$/^0/$@both-n5-pick s6/comp/$/run/$/^0/$@both-n5-done s6/comp/$/run/$/^0/$@both-n5-next s6/comp/$/run/$/^0/$@both-n5 s6/comp/$/run/$/^0/$@nary-n5 s6/comp/$/run/$/^0/$@both-hint-static s6/comp/$/run/$/^0/$@nary-hint-static s6/comp/$/run/$/^0/$@mono-hint-static s6/comp/$/run/$/^0/$@both-call-indirect s6/comp/$/run/$/^0/$@nary-call-indirect s6/comp/$/run/$/^0/$@both-mean-const s6/comp/$/run/$/^0/$@nary-mean-const s6/comp/$/run/$/^0/$@nary-mean-open s6/comp/$/run/$/^0/$@nary-mean s6/comp/$/run/$/^0/$@both-n6-simple s6/comp/$/run/$/^0/$@both-n6 s6/comp/$/run/$/^0/$@nary-n6 s6/comp/$/run/$/^0/$@both-call-pure s6/comp/$/run/$/^0/$@nary-call-pure s6/comp/$/run/$/^0/$@mono-call-pure s6/comp/$/run/$/^0/$@mono-n6 s6/comp/$/run/$/^0/$@mono-n3 s6/comp/$/run/$/^0/$@mono-n5 s6/comp/$/run/$/^0/$@mono-call-indirect s6/comp/$/run/$/^0/$@mono-mean-const s6/comp/$/run/$/^0/$@mono-mean-open s6/comp/$/run/$/^0/$@nary-call-next-nil-noring s6/comp/$/run/$/^0/$@nary-call-next-nil-ring s6/comp/$/run/$/^0/$@nary-call-next-atom s6/comp/$/run/$/^0/$@nary-call-next-cell s6/comp/$/run/$/^0/$@nary-call-done-nil-noring s6/comp/$/run/$/^0/$@nary-call-done-nil-ring s6/comp/$/run/$/^0/$@nary-call-pick-nil-noring s6/comp/$/run/$/^0/$@nary-call-pick-nil-ring s6/comp/$/run/$/^0/$@nary-call-done-atom s6/comp/$/run/$/^0/$@nary-call-done-cell s6/comp/$/run/$/^0/$@nary-call-pick-atom s6/comp/$/run/$/^0/$@nary-call-pick-cell s6/comp/$/run/$/^0/$@nary-n2 s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/run/$/^0/$@mono-call-done-nil-noring s6/comp/$/run/$/^0/$@mono-call-done-nil-ring s6/comp/$/run/$/^0/$@mono-call-done-atom s6/comp/$/run/$/^0/$@mono-call-done-cell s6/comp/$/run/$/^0/$@mono-call-pick-nil-noring s6/comp/$/run/$/^0/$@mono-call-pick-nil-ring s6/comp/$/run/$/^0/$@mono-call-pick-atom s6/comp/$/run/$/^0/$@mono-call-pick-cell s6/comp/$/run/$/^0/$@mono-call-next-nil-noring s6/comp/$/run/$/^0/$@mono-call-next-nil-ring s6/comp/$/run/$/^0/$@mono-call-next-atom s6/comp/$/run/$/^0/$@mono-call-next-cell s6/comp/$/run/$/^0/$@mono-call s6/comp/$/run/$/^0/$@mono-trap s6/comp/$/run/$@mono.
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

theorem row88_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row88/».row.k x) :
    minkR lib gul t x formula88 = nommG lib gul t x «row88/».nomm :=
  (show store.env «row88/».row.f = formula88 from bell88_formula) ▸ «row88/».runs_nomm lib gul t hx

theorem row89_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row89/».row.k x) :
    minkR lib gul t x formula89 = nommG lib gul t x «row89/».nomm :=
  (show store.env «row89/».row.f = formula89 from bell89_formula) ▸ «row89/».runs_nomm lib gul t hx

theorem row93_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row93/».row.k x) :
    minkR lib gul t x formula93 = nommG lib gul t x «row93/».nomm :=
  (show store.env «row93/».row.f = formula93 from bell93_formula) ▸ «row93/».runs_nomm lib gul t hx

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

theorem row140_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row140/».row.k x) :
    minkR lib gul t x formula140 = nommG lib gul t x «row140/».nomm :=
  (show store.env «row140/».row.f = formula140 from bell140_formula) ▸ «row140/».runs_nomm lib gul t hx

theorem row158_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row158/».row.k x) :
    minkR lib gul t x formula158 = nommG lib gul t x «row158/».nomm :=
  (show store.env «row158/».row.f = formula158 from bell158_formula) ▸ «row158/».runs_nomm lib gul t hx

theorem row183_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row183/».row.k x) :
    minkR lib gul t x formula183 = nommG lib gul t x «row183/».nomm :=
  (show store.env «row183/».row.f = formula183 from bell183_formula) ▸ «row183/».runs_nomm lib gul t hx

theorem row184_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row184/».row.k x) :
    minkR lib gul t x formula184 = nommG lib gul t x «row184/».nomm :=
  (show store.env «row184/».row.f = formula184 from bell184_formula) ▸ «row184/».runs_nomm lib gul t hx

theorem row203_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row203/».row.k x) :
    minkR lib gul t x formula203 = nommG lib gul t x «row203/».nomm :=
  (show store.env «row203/».row.f = formula203 from bell203_formula) ▸ «row203/».runs_nomm lib gul t hx

theorem row208_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row208/».row.k x) :
    minkR lib gul t x formula208 = nommG lib gul t x «row208/».nomm :=
  (show store.env «row208/».row.f = formula208 from bell208_formula) ▸ «row208/».runs_nomm lib gul t hx

theorem row211_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row211/».row.k x) :
    minkR lib gul t x formula211 = nommG lib gul t x «row211/».nomm :=
  (show store.env «row211/».row.f = formula211 from bell211_formula) ▸ «row211/».runs_nomm lib gul t hx

theorem row212_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row212/».row.k x) :
    minkR lib gul t x formula212 = nommG lib gul t x «row212/».nomm :=
  (show store.env «row212/».row.f = formula212 from bell212_formula) ▸ «row212/».runs_nomm lib gul t hx

theorem row215_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row215/».row.k x) :
    minkR lib gul t x formula215 = nommG lib gul t x «row215/».nomm :=
  (show store.env «row215/».row.f = formula215 from bell215_formula) ▸ «row215/».runs_nomm lib gul t hx

theorem row219_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row219/».row.k x) :
    minkR lib gul t x formula219 = nommG lib gul t x «row219/».nomm :=
  (show store.env «row219/».row.f = formula219 from bell219_formula) ▸ «row219/».runs_nomm lib gul t hx

theorem row220_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row220/».row.k x) :
    minkR lib gul t x formula220 = nommG lib gul t x «row220/».nomm :=
  (show store.env «row220/».row.f = formula220 from bell220_formula) ▸ «row220/».runs_nomm lib gul t hx

theorem row223_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row223/».row.k x) :
    minkR lib gul t x formula223 = nommG lib gul t x «row223/».nomm :=
  (show store.env «row223/».row.f = formula223 from bell223_formula) ▸ «row223/».runs_nomm lib gul t hx

theorem row226_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row226/».row.k x) :
    minkR lib gul t x formula226 = nommG lib gul t x «row226/».nomm :=
  (show store.env «row226/».row.f = formula226 from bell226_formula) ▸ «row226/».runs_nomm lib gul t hx

theorem row227_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x formula227 = nommG lib gul t x «row227/».nomm :=
  (show store.env «row227/».row.f = formula227 from bell227_formula) ▸ «row227/».runs_nomm lib gul t hx

theorem row240_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row240/».row.k x) :
    minkR lib gul t x formula240 = nommG lib gul t x «row240/».nomm :=
  (show store.env «row240/».row.f = formula240 from bell240_formula) ▸ «row240/».runs_nomm lib gul t hx

theorem row255_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row255/».row.k x) :
    minkR lib gul t x formula255 = nommG lib gul t x «row255/».nomm :=
  (show store.env «row255/».row.f = formula255 from bell255_formula) ▸ «row255/».runs_nomm lib gul t hx

theorem row257_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row257/».row.k x) :
    minkR lib gul t x formula257 = nommG lib gul t x «row257/».nomm :=
  (show store.env «row257/».row.f = formula257 from bell257_formula) ▸ «row257/».runs_nomm lib gul t hx

theorem row258_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row258/».row.k x) :
    minkR lib gul t x formula258 = nommG lib gul t x «row258/».nomm :=
  (show store.env «row258/».row.f = formula258 from bell258_formula) ▸ «row258/».runs_nomm lib gul t hx

theorem row267_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row267/».row.k x) :
    minkR lib gul t x formula267 = nommG lib gul t x «row267/».nomm :=
  (show store.env «row267/».row.f = formula267 from bell267_formula) ▸ «row267/».runs_nomm lib gul t hx

theorem row278_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row278/».row.k x) :
    minkR lib gul t x formula278 = nommG lib gul t x «row278/».nomm :=
  (show store.env «row278/».row.f = formula278 from bell278_formula) ▸ «row278/».runs_nomm lib gul t hx

theorem row279_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row279/».row.k x) :
    minkR lib gul t x formula279 = nommG lib gul t x «row279/».nomm :=
  (show store.env «row279/».row.f = formula279 from bell279_formula) ▸ «row279/».runs_nomm lib gul t hx

theorem row292_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row292/».row.k x) :
    minkR lib gul t x formula292 = nommG lib gul t x «row292/».nomm :=
  (show store.env «row292/».row.f = formula292 from bell292_formula) ▸ «row292/».runs_nomm lib gul t hx

theorem row297_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row297/».row.k x) :
    minkR lib gul t x formula297 = nommG lib gul t x «row297/».nomm :=
  (show store.env «row297/».row.f = formula297 from bell297_formula) ▸ «row297/».runs_nomm lib gul t hx

theorem row300_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row300/».row.k x) :
    minkR lib gul t x formula300 = nommG lib gul t x «row300/».nomm :=
  (show store.env «row300/».row.f = formula300 from bell300_formula) ▸ «row300/».runs_nomm lib gul t hx

theorem row302_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row302/».row.k x) :
    minkR lib gul t x formula302 = nommG lib gul t x «row302/».nomm :=
  (show store.env «row302/».row.f = formula302 from bell302_formula) ▸ «row302/».runs_nomm lib gul t hx

theorem row307_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row307/».row.k x) :
    minkR lib gul t x formula307 = nommG lib gul t x «row307/».nomm :=
  (show store.env «row307/».row.f = formula307 from bell307_formula) ▸ «row307/».runs_nomm lib gul t hx

theorem row308_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row308/».row.k x) :
    minkR lib gul t x formula308 = nommG lib gul t x «row308/».nomm :=
  (show store.env «row308/».row.f = formula308 from bell308_formula) ▸ «row308/».runs_nomm lib gul t hx

theorem row314_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row314/».row.k x) :
    minkR lib gul t x formula314 = nommG lib gul t x «row314/».nomm :=
  (show store.env «row314/».row.f = formula314 from bell314_formula) ▸ «row314/».runs_nomm lib gul t hx

theorem row318_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row318/».row.k x) :
    minkR lib gul t x formula318 = nommG lib gul t x «row318/».nomm :=
  (show store.env «row318/».row.f = formula318 from bell318_formula) ▸ «row318/».runs_nomm lib gul t hx

theorem row319_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x formula319 = nommG lib gul t x «row319/».nomm :=
  (show store.env «row319/».row.f = formula319 from bell319_formula) ▸ «row319/».runs_nomm lib gul t hx

theorem row323_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row323/».row.k x) :
    minkR lib gul t x formula323 = nommG lib gul t x «row323/».nomm :=
  (show store.env «row323/».row.f = formula323 from bell323_formula) ▸ «row323/».runs_nomm lib gul t hx

theorem row324_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row324/».row.k x) :
    minkR lib gul t x formula324 = nommG lib gul t x «row324/».nomm :=
  (show store.env «row324/».row.f = formula324 from bell324_formula) ▸ «row324/».runs_nomm lib gul t hx

theorem row325_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row325/».row.k x) :
    minkR lib gul t x formula325 = nommG lib gul t x «row325/».nomm :=
  (show store.env «row325/».row.f = formula325 from bell325_formula) ▸ «row325/».runs_nomm lib gul t hx

theorem row326_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row326/».row.k x) :
    minkR lib gul t x formula326 = nommG lib gul t x «row326/».nomm :=
  (show store.env «row326/».row.f = formula326 from bell326_formula) ▸ «row326/».runs_nomm lib gul t hx

theorem row327_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row327/».row.k x) :
    minkR lib gul t x formula327 = nommG lib gul t x «row327/».nomm :=
  (show store.env «row327/».row.f = formula327 from bell327_formula) ▸ «row327/».runs_nomm lib gul t hx

theorem row335_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row335/».row.k x) :
    minkR lib gul t x formula335 = nommG lib gul t x «row335/».nomm :=
  (show store.env «row335/».row.f = formula335 from bell335_formula) ▸ «row335/».runs_nomm lib gul t hx

theorem row336_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row336/».row.k x) :
    minkR lib gul t x formula336 = nommG lib gul t x «row336/».nomm :=
  (show store.env «row336/».row.f = formula336 from bell336_formula) ▸ «row336/».runs_nomm lib gul t hx

theorem row339_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row339/».row.k x) :
    minkR lib gul t x formula339 = nommG lib gul t x «row339/».nomm :=
  (show store.env «row339/».row.f = formula339 from bell339_formula) ▸ «row339/».runs_nomm lib gul t hx

theorem row341_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row341/».row.k x) :
    minkR lib gul t x formula341 = nommG lib gul t x «row341/».nomm :=
  (show store.env «row341/».row.f = formula341 from bell341_formula) ▸ «row341/».runs_nomm lib gul t hx

theorem row342_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row342/».row.k x) :
    minkR lib gul t x formula342 = nommG lib gul t x «row342/».nomm :=
  (show store.env «row342/».row.f = formula342 from bell342_formula) ▸ «row342/».runs_nomm lib gul t hx

theorem row348_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row348/».row.k x) :
    minkR lib gul t x formula348 = nommG lib gul t x «row348/».nomm :=
  (show store.env «row348/».row.f = formula348 from bell348_formula) ▸ «row348/».runs_nomm lib gul t hx

theorem row349_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row349/».row.k x) :
    minkR lib gul t x formula349 = nommG lib gul t x «row349/».nomm :=
  (show store.env «row349/».row.f = formula349 from bell349_formula) ▸ «row349/».runs_nomm lib gul t hx

theorem row352_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row352/».row.k x) :
    minkR lib gul t x formula352 = nommG lib gul t x «row352/».nomm :=
  (show store.env «row352/».row.f = formula352 from bell352_formula) ▸ «row352/».runs_nomm lib gul t hx

theorem row353_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row353/».row.k x) :
    minkR lib gul t x formula353 = nommG lib gul t x «row353/».nomm :=
  (show store.env «row353/».row.f = formula353 from bell353_formula) ▸ «row353/».runs_nomm lib gul t hx

theorem row363_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row363/».row.k x) :
    minkR lib gul t x formula363 = nommG lib gul t x «row363/».nomm :=
  (show store.env «row363/».row.f = formula363 from bell363_formula) ▸ «row363/».runs_nomm lib gul t hx

theorem row368_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row368/».row.k x) :
    minkR lib gul t x formula368 = nommG lib gul t x «row368/».nomm :=
  (show store.env «row368/».row.f = formula368 from bell368_formula) ▸ «row368/».runs_nomm lib gul t hx

theorem row375_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row375/».row.k x) :
    minkR lib gul t x formula375 = nommG lib gul t x «row375/».nomm :=
  (show store.env «row375/».row.f = formula375 from bell375_formula) ▸ «row375/».runs_nomm lib gul t hx

theorem row382_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row382/».row.k x) :
    minkR lib gul t x formula382 = nommG lib gul t x «row382/».nomm :=
  (show store.env «row382/».row.f = formula382 from bell382_formula) ▸ «row382/».runs_nomm lib gul t hx

theorem row383_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row383/».row.k x) :
    minkR lib gul t x formula383 = nommG lib gul t x «row383/».nomm :=
  (show store.env «row383/».row.f = formula383 from bell383_formula) ▸ «row383/».runs_nomm lib gul t hx

theorem row384_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row384/».row.k x) :
    minkR lib gul t x formula384 = nommG lib gul t x «row384/».nomm :=
  (show store.env «row384/».row.f = formula384 from bell384_formula) ▸ «row384/».runs_nomm lib gul t hx

theorem row389_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row389/».row.k x) :
    minkR lib gul t x formula389 = nommG lib gul t x «row389/».nomm :=
  (show store.env «row389/».row.f = formula389 from bell389_formula) ▸ «row389/».runs_nomm lib gul t hx

theorem row418_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row418/».row.k x) :
    minkR lib gul t x formula418 = nommG lib gul t x «row418/».nomm :=
  (show store.env «row418/».row.f = formula418 from bell418_formula) ▸ «row418/».runs_nomm lib gul t hx

theorem row421_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row421/».row.k x) :
    minkR lib gul t x formula421 = nommG lib gul t x «row421/».nomm :=
  (show store.env «row421/».row.f = formula421 from bell421_formula) ▸ «row421/».runs_nomm lib gul t hx

theorem row424_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row424/».row.k x) :
    minkR lib gul t x formula424 = nommG lib gul t x «row424/».nomm :=
  (show store.env «row424/».row.f = formula424 from bell424_formula) ▸ «row424/».runs_nomm lib gul t hx

theorem row425_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row425/».row.k x) :
    minkR lib gul t x formula425 = nommG lib gul t x «row425/».nomm :=
  (show store.env «row425/».row.f = formula425 from bell425_formula) ▸ «row425/».runs_nomm lib gul t hx

theorem row429_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row429/».row.k x) :
    minkR lib gul t x formula429 = nommG lib gul t x «row429/».nomm :=
  (show store.env «row429/».row.f = formula429 from bell429_formula) ▸ «row429/».runs_nomm lib gul t hx

theorem row434_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row434/».row.k x) :
    minkR lib gul t x formula434 = nommG lib gul t x «row434/».nomm :=
  (show store.env «row434/».row.f = formula434 from bell434_formula) ▸ «row434/».runs_nomm lib gul t hx

theorem row448_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row448/».row.k x) :
    minkR lib gul t x formula448 = nommG lib gul t x «row448/».nomm :=
  (show store.env «row448/».row.f = formula448 from bell448_formula) ▸ «row448/».runs_nomm lib gul t hx

theorem row490_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row490/».row.k x) :
    minkR lib gul t x formula490 = nommG lib gul t x «row490/».nomm :=
  (show store.env «row490/».row.f = formula490 from bell490_formula) ▸ «row490/».runs_nomm lib gul t hx

theorem row502_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row502/».row.k x) :
    minkR lib gul t x formula502 = nommG lib gul t x «row502/».nomm :=
  (show store.env «row502/».row.f = formula502 from bell502_formula) ▸ «row502/».runs_nomm lib gul t hx

theorem row523_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row523/».row.k x) :
    minkR lib gul t x formula523 = nommG lib gul t x «row523/».nomm :=
  (show store.env «row523/».row.f = formula523 from bell523_formula) ▸ «row523/».runs_nomm lib gul t hx

theorem row540_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row540/».row.k x) :
    minkR lib gul t x formula540 = nommG lib gul t x «row540/».nomm :=
  (show store.env «row540/».row.f = formula540 from bell540_formula) ▸ «row540/».runs_nomm lib gul t hx

theorem row541_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row541/».row.k x) :
    minkR lib gul t x formula541 = nommG lib gul t x «row541/».nomm :=
  (show store.env «row541/».row.f = formula541 from bell541_formula) ▸ «row541/».runs_nomm lib gul t hx

theorem formula0_fold : Pill.comp.add_ops.battery = formula0 := rfl
theorem formula1_fold : Pill.comp.emir.battery = formula1 := rfl
theorem formula2_fold : Pill.comp.emit.battery = formula2 := rfl
theorem formula3_fold : Pill.comp.bomb.battery = formula3 := rfl
theorem formula4_fold : (C (A 8) x540) = formula4 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x533) (C (C (A 0) (A 5)) (C (A 0) (A 59)))))))) = formula7 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 8) x534) x536)) = formula9 := rfl
theorem formula5_fold : (C (A 8) x544) = formula5 := rfl
theorem formula6_fold : x545 = formula6 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x550 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula16 := rfl
theorem formula180_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x528))))) = formula180 := rfl
theorem formula182_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x549)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31)))))))) = formula182 := rfl
theorem formula8_fold : (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) Pill.nh8ab6a7fef1cc)) Pill.comp.hc5808a113229))) = formula8 := rfl
theorem formula103_fold : (C (A 8) (C (C (A 8) x564) Pill.comp.hbc3df32630ef)) = formula103 := rfl
theorem formula107_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) x562)) = formula107 := rfl
theorem formula109_fold : (C (A 8) (C (C (A 8) x555) (C (C (A 0) (A 4)) (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 686) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) Pill.comp.h864c8ffaa2dc))) (C (A 0) (A 5))))))) = formula109 := rfl
theorem formula114_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 536870911)))) Pill.nh34a9b962c44f)) (C (A 6) (C (C (A 0) (A 8)) x567)))))) = formula114 := rfl
theorem formula10_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 1364) (C (A 0) (A 15)))) Pill.comp.h8db95583458a))) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1006))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) x4))) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 0) (A 4094)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) x573))) (C (A 0) (A 2)))))))))) = formula12 := rfl
theorem formula13_fold : (C (A 8) x2) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x575))))) Pill.comp.hbc3df32630ef)) = formula14 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 8) (C (C (A 7) x576) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula15 := rfl
theorem formula101_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula101 := rfl
theorem formula96_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula96 := rfl
theorem formula100_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula100 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x550 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula17 := rfl
theorem formula99_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula99 := rfl
theorem formula18_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x550 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula18 := rfl
theorem formula98_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula98 := rfl
theorem formula19_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x550 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula19 := rfl
theorem formula97_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula97 := rfl
theorem formula20_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x550 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula20 := rfl
theorem formula95_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula95 := rfl
theorem formula21_fold : (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef)) = formula22 := rfl
theorem formula23_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x580)))))))))) = formula23 := rfl
theorem formula24_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x582))) (C (A 0) (A 0))))) = formula24 := rfl
theorem formula25_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) x585)))) = formula25 := rfl
theorem formula26_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x589)))) = formula26 := rfl
theorem formula27_fold : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x589))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula27 := rfl
theorem formula28_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6))))) = formula28 := rfl
theorem formula29_fold : (C (A 7) x596) = formula29 := rfl
theorem formula30_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c)) = formula30 := rfl
theorem formula31_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23926) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 232)) (C (A 0) (A 236)))) (C (A 0) (A 2)))))))))) (C (A 7) x598))))) = formula31 := rfl
theorem formula32_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x599))))))))))) = formula32 := rfl
theorem formula33_fold : Pill.comp.must.battery = formula33 := rfl
theorem formula34_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x601)) = formula34 := rfl
theorem formula35_fold : Pill.comp.split_need.battery = formula35 := rfl
theorem formula36_fold : (C (A 6) x611) = formula36 := rfl
theorem formula37_fold : (C (A 7) x612) = formula37 := rfl
theorem formula38_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x613)) = formula38 := rfl
theorem formula39_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.h700d8ac5cc8b))) = formula39 := rfl
theorem formula94_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula94 := rfl
theorem formula40_fold : (C (A 6) x616) = formula40 := rfl
theorem formula41_fold : Pill.comp.split_sure.battery = formula41 := rfl
theorem formula42_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x620)) = formula42 := rfl
theorem formula43_fold : Pill.comp.set_tag.battery = formula43 := rfl
theorem formula44_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x621) (C (C (A 0) (A 56)) (C (A 0) (A 5))))))))))) = formula44 := rfl
theorem formula45_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x633))))) = formula45 := rfl
theorem formula46_fold : (C (A 8) Pill.comp.hb5bbac196261) = formula46 := rfl
theorem formula47_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x634))) = formula47 := rfl
theorem formula48_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) x641))))) = formula48 := rfl
theorem formula49_fold : Pill.comp.from_sure.battery = formula49 := rfl
theorem formula50_fold : (C (A 8) x642) = formula50 := rfl
theorem formula51_fold : Pill.comp.from.battery = formula51 := rfl
theorem formula52_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0)))))) = formula52 := rfl
theorem formula53_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x644))))))) = formula53 := rfl
theorem formula54_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x656))))))) = formula54 := rfl
theorem formula55_fold : (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x657 (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula55 := rfl
theorem formula56_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x658 x666)))))) = formula56 := rfl
theorem formula57_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x669)) = formula57 := rfl
theorem formula58_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula58 := rfl
theorem formula59_fold : (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x670)))) = formula59 := rfl
theorem formula60_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula60 := rfl
theorem formula61_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x673))) = formula61 := rfl
theorem formula62_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x674))))) = formula62 := rfl
theorem formula63_fold : (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) x675)) (C (A 0) (A 2))))))))) (C (A 0) (A 30)))) = formula63 := rfl
theorem formula64_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x678)))) = formula64 := rfl
theorem formula66_fold : (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhcadcf37a4f6d x690))))) = formula66 := rfl
theorem formula93_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x686))))))) = formula93 := rfl
theorem formula67_fold : (C (A 6) x692) = formula67 := rfl
theorem formula68_fold : (C (A 6) x698) = formula68 := rfl
theorem formula69_fold : (C (A 6) x701) = formula69 := rfl
theorem formula70_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x702) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula70 := rfl
theorem formula71_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x703) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula71 := rfl
theorem formula72_fold : Pill.safe_nomm.battery = formula72 := rfl
theorem formula73_fold : Pill.safe_fol_fol.battery = formula73 := rfl
theorem formula74_fold : (C (A 8) (C (C (A 0) (A 103)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x704) (C (A 7) x711))))))) = formula74 := rfl
theorem formula75_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x714)))) = formula75 := rfl
theorem formula208_fold : (C (A 8) (C x712 (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula208 := rfl
theorem formula76_fold : (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) = formula76 := rfl
theorem formula77_fold : (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30)))) = formula77 := rfl
theorem formula78_fold : Pill.comp.h339ea2e68ca4 = formula78 := rfl
theorem formula79_fold : (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) x718))) = formula79 := rfl
theorem formula80_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 31742)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C x719 x721)))))))) = formula80 := rfl
theorem formula81_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x725)) = formula81 := rfl
theorem formula82_fold : (C (A 6) x734) = formula82 := rfl
theorem formula89_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x733)))) = formula89 := rfl
theorem formula83_fold : (C (A 8) (C (C (A 9) (C (A 2731) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2)))))))) = formula83 := rfl
theorem formula84_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x736))))) = formula84 := rfl
theorem formula88_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x736))) = formula88 := rfl
theorem formula85_fold : (C (A 6) x740) = formula85 := rfl
theorem formula86_fold : (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h2fec589b6286) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 116)))) (C (A 1) (A 1))))) x778))))) = formula86 := rfl
theorem formula128_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hd812781272a7))) = formula128 := rfl
theorem formula130_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 228))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 6) x742)))) = formula130 := rfl
theorem formula132_fold : Pill.comp.split.battery = formula132 := rfl
theorem formula133_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 44799) (C (A 0) (A 127)))) Pill.comp.h718d5d81c994)) x758)) (C (A 0) (A 0))))) = formula133 := rfl
theorem formula134_fold : (C (A 8) (C (C (A 10) (C (C (A 2) (C (A 1) (C (C (A 1701736302) (A 0)) (A 0)))) (C (A 0) (A 50)))) (C (A 8) x760))) = formula134 := rfl
theorem formula135_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x768)) = formula135 := rfl
theorem formula136_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x743) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x744)))))))))) = formula136 := rfl
theorem formula137_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x767))))))))) = formula137 := rfl
theorem formula138_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 222))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 Pill.comp.hbe68cd0948e4)))) (C (A 0) (A 0))))) = formula138 := rfl
theorem formula87_fold : (C (A 8) (C (C (A 1) Pill.comp.hde6d22805346) (C (A 9) (C (A 5) (C (A 0) (A 1)))))) = formula87 := rfl
theorem formula409_fold : (C (A 6) (C (C (A 6) x780) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 3062775) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x781)))))))))) = formula409 := rfl
theorem formula426_fold : (C (A 6) x784) = formula426 := rfl
theorem formula370_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x784)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula370 := rfl
theorem formula320_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x785) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x786) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh09907a7ded25))))))))))))) = formula320 := rfl
theorem formula238_fold : (C (A 8) x788) = formula238 := rfl
theorem formula277_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.hee3f3036228f)) x791)) = formula277 := rfl
theorem formula343_fold : (C (A 6) x796) = formula343 := rfl
theorem formula268_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x798))) = formula268 := rfl
theorem formula144_fold : (C (A 8) x801) = formula144 := rfl
theorem formula146_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x800))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula146 := rfl
theorem formula499_fold : (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.ha96cc1666cc0))))) = formula499 := rfl
theorem formula331_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x803) (C (A 8) Pill.comp.h7f0bba18e59c)))) = formula331 := rfl
theorem formula252_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x804))))) = formula252 := rfl
theorem formula380_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 0) (A 0)) Pill.comp.h91fd02383e0a))) = formula380 := rfl
theorem formula153_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x805) (C (A 0) (A 2)))))))) Pill.comp.h07c05d379bd2)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x806))))) = formula153 := rfl
theorem formula386_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x807)))))) = formula386 := rfl
theorem formula345_fold : (C (A 6) x808) = formula345 := rfl
theorem formula276_fold : (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (A 0) (A 254)) (C (A 0) (A 6))) (C (A 0) (A 16382))) (C (A 6) x813)))) = formula276 := rfl
theorem formula275_fold : (C (A 6) x814) = formula275 := rfl
theorem formula269_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x763))) = formula269 := rfl
theorem formula154_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x800))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula154 := rfl
theorem formula170_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x816)))))) = formula170 := rfl
theorem formula242_fold : (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula242 := rfl
theorem formula323_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula323 := rfl
theorem formula169_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x818))))))))) = formula169 := rfl
theorem formula264_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x828))))) = formula264 := rfl
theorem formula174_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x828)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula174 := rfl
theorem formula142_fold : (C (A 7) (C (C (A 8) x831) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1)))))) = formula142 := rfl
theorem formula321_fold : x830 = formula321 := rfl
theorem formula347_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x837))) (C (A 0) (A 0))))))))) = formula347 := rfl
theorem formula143_fold : x830 = formula143 := rfl
theorem formula162_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x846) (C (A 0) (A 0))))))))) = formula162 := rfl
theorem formula151_fold : x830 = formula151 := rfl
theorem formula166_fold : (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x852))) = formula166 := rfl
theorem formula147_fold : x830 = formula147 := rfl
theorem formula164_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x862))) = formula164 := rfl
theorem formula239_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x864))))))) = formula239 := rfl
theorem formula168_fold : (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 8) x866) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 244)))) (C (C (A 6) (C Pill.comp.ha5658211f050 x867)) (C (A 11) x871)))))))) = formula168 := rfl
theorem formula167_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x843))))) = formula167 := rfl
theorem formula498_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x872) (C (A 8) x874)))))) = formula498 := rfl
theorem formula430_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x875)) = formula430 := rfl
theorem formula251_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x876))))) = formula251 := rfl
theorem formula175_fold : (C (A 6) x879) = formula175 := rfl
theorem formula177_fold : Pill.comp.copy_tag.battery = formula177 := rfl
theorem formula171_fold : (C (A 6) x880) = formula171 := rfl
theorem formula172_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x881) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x882))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x889)))))))) = formula172 := rfl
theorem formula176_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x897))) (C (A 0) (A 0))))) = formula176 := rfl
theorem formula173_fold : (C (A 6) x904) = formula173 := rfl
theorem formula376_fold : (C (A 6) x906) = formula376 := rfl
theorem formula150_fold : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) (C (A 6) x906)) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula150 := rfl
theorem formula248_fold : (C (A 6) x915) = formula248 := rfl
theorem formula324_fold : (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)) = formula324 := rfl
theorem formula325_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x907))) = formula325 := rfl
theorem formula326_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2)))))))) = formula326 := rfl
theorem formula327_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)) = formula327 := rfl
theorem formula377_fold : (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C x916 (C (A 0) (A 2)))))))) = formula377 := rfl
theorem formula152_fold : (C (A 8) x918) = formula152 := rfl
theorem formula245_fold : (C (A 6) x920) = formula245 := rfl
theorem formula246_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x921)))))))))) = formula246 := rfl
theorem formula247_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x922))))))) = formula247 := rfl
theorem formula148_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 x927))))) = formula148 := rfl
theorem formula149_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x934)))) = formula149 := rfl
theorem formula344_fold : (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula344 := rfl
theorem formula271_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x936)))))) = formula271 := rfl
theorem formula270_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x938)))))) = formula270 := rfl
theorem formula158_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula158 := rfl
theorem formula209_fold : (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x945)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula209 := rfl
theorem formula140_fold : (C (A 9) (C (A 97710) (C (A 0) (A 511)))) = formula140 := rfl
theorem formula282_fold : (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5)))))))))) = formula282 := rfl
theorem formula283_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d))))) = formula283 := rfl
theorem formula284_fold : (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5)))))))))) = formula284 := rfl
theorem formula308_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) = formula308 := rfl
theorem formula211_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula211 := rfl
theorem formula212_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula212 := rfl
theorem formula316_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x551) Pill.comp.h50171f255803)))))) (C (A 0) (A 2)))))))) = formula316 := rfl
theorem formula226_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula226 := rfl
theorem formula335_fold : (C (A 8) (C (C (A 1) (C (A 6) x953)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula335 := rfl
theorem formula267_fold : (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x547) Pill.comp.hbc3df32630ef)) = formula267 := rfl
theorem formula340_fold : (C (A 8) (C (C (A 8) x564) Pill.comp.hbc3df32630ef)) = formula340 := rfl
theorem formula341_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula341 := rfl
theorem formula342_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula342 := rfl
theorem formula297_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula297 := rfl
theorem formula300_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula300 := rfl
theorem formula360_fold : (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) = formula360 := rfl
theorem formula364_fold : (C (A 8) x713) = formula364 := rfl
theorem formula319_fold : (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula319 := rfl
theorem formula382_fold : (C (A 6) x953) = formula382 := rfl
theorem formula383_fold : (C (A 6) (C Pill.nh90a21972b4da (C (C (A 0) (A 13)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 3))))))) = formula383 := rfl
theorem formula416_fold : (C (A 6) x526) = formula416 := rfl
theorem formula352_fold : (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))) x950))))))))) = formula352 := rfl
theorem formula419_fold : (C (C (A 1) (A 1702063986)) (C (C (A 1) (C (C (A 47) (A 0)) (C (C (A 47) (A 0)) (A 0)))) (C (A 8) x954))) = formula419 := rfl
theorem formula353_fold : (C (A 0) (A 28)) = formula353 := rfl
theorem formula434_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1))) = formula434 := rfl
theorem formula384_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula384 := rfl
theorem formula388_fold : (C (A 8) (C (C (A 0) (A 990)) (C (A 8) x963))) = formula388 := rfl
theorem formula389_fold : (C (A 6) (C (C (A 0) (A 2046)) x978)) = formula389 := rfl
theorem formula401_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x972))))) = formula401 := rfl
theorem formula402_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) x979)))))) = formula402 := rfl
theorem formula403_fold : (C (A 7) x956) = formula403 := rfl
theorem formula467_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) Pill.nhaf95c33bf956))))) = formula467 := rfl
theorem formula468_fold : (C (A 7) (C (C (A 9) (C (A 22526) (C (A 0) (A 1)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) = formula468 := rfl
theorem formula421_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula421 := rfl
theorem formula425_fold : (C (A 6) x981) = formula425 := rfl
theorem formula497_fold : (C (A 8) x982) = formula497 := rfl
theorem formula502_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4078)))) (C (C (A 0) (A 0)) (C (A 0) (A 4078))))))) (C (A 7) (C (C (A 10) (C (C (A 8174) (C (A 0) (A 5))) (C (A 0) (A 1)))) x984)))))))) = formula502 := rfl
theorem formula399_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x986))) = formula399 := rfl
theorem formula555_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 124)))) (C (A 0) (A 2)))))))) = formula555 := rfl
theorem formula447_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x989 (C (A 6) x995))))))))))) = formula447 := rfl
theorem formula523_fold : (C (A 6) (C Pill.nh83189edbb534 (C x989 (C (A 6) x995)))) = formula523 := rfl
theorem formula581_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) x54))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula581 := rfl
theorem formula540_fold : (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22527) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 1) (A 0))))))))) = formula540 := rfl
theorem formula541_fold : (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a)) = formula541 := rfl
theorem formula593_fold : (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 48893) (C (A 0) (A 1))))))) (C (A 0) (A 2)))))))))) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula593 := rfl
theorem formula17_canon : formula17 = formula16 := rfl
theorem formula18_canon : formula18 = formula16 := rfl
theorem formula19_canon : formula19 = formula16 := rfl
theorem formula20_canon : formula20 = formula16 := rfl
theorem formula27_fold_nested : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula26) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula27 := rfl
theorem formula63_fold_nested : (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula353 x675)) (C (A 0) (A 2))))))))) (C (A 0) (A 30)))) = formula63 := rfl
theorem formula83_fold_nested : (C (A 8) (C (C (A 9) (C (A 2731) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula353 (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2)))))))) = formula83 := rfl
theorem formula84_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula88)) = formula84 := rfl
theorem formula370_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) formula426) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula370 := rfl
theorem formula386_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) formula353)) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x807)))))) = formula386 := rfl
theorem formula174_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula264) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula174 := rfl
theorem formula498_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) formula353)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x872) (C (A 8) x874)))))) = formula498 := rfl
theorem formula150_fold_nested : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) formula376) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula150 := rfl
theorem formula283_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) formula353) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d))))) = formula283 := rfl
theorem formula316_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula353 (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x551) Pill.comp.h50171f255803)))))) (C (A 0) (A 2)))))))) = formula316 := rfl
theorem formula335_fold_nested : (C (A 8) (C (C (A 1) formula382) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula335 := rfl
theorem formula383_fold_nested : (C (A 6) (C Pill.nh90a21972b4da (C (C (A 0) (A 13)) (C (A 7) (C (C (A 8) (C (C (A 1) formula434) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 3))))))) = formula383 := rfl
theorem formula555_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C formula353 (C (A 0) (A 124)))) (C (A 0) (A 2)))))))) = formula555 := rfl
theorem formula447_fold_nested : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula523))))))) = formula447 := rfl

end Gen.RunTrap
end Link
end Formalization
