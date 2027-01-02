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
import proofs.Link.Run.DoneNext
import proofs.Model.Ska.CompRets
import proofs.Model.Ska.RunShape
import proofs.Link.Molds.Soft
import proofs.Model.Ska.SofModel
import proofs.Link.Support.Once
import proofs.Model.Ska.FolLoop
import proofs.Link.Support.SfForm
import proofs.Model.Ska.SccLoopSoft
import proofs.Link.Support.SfForm
import proofs.Link.Library.SpinArm
import proofs.Link.Run.SpinSplit
import proofs.Link.Molds.Bell
import proofs.Link.Hoon.TreapMap
import proofs.Link.Molds.Goal
import proofs.Link.Molds.Nomm
import proofs.Link.Molds.Sock
import proofs.Link.Molds.Jmp
import proofs.Link.Run.AllIn
import proofs.Link.Run.SoftSplit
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
import proofs.Link.Compile.LayOf
import proofs.Link.Run.LerfArm
import proofs.Link.Run.Sect
import proofs.Link.Support.OnceCellSound
import proofs.Link.Run.RetsArm
import proofs.Link.Run.SpreadArm
import proofs.Link.Compile.CoerceSure

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-sure/$ s7/need/$ s7/lazy-way/$ s15/set/$/^0/$#1 s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/rets-need/$ s6/comp/$/run/$/^0/mine s6/comp/$/run/$/^0/done-next s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-ent-if/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/hinted/$ s6/need-soft/$ s6/none-equivalent/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-name/$@door-form s6/comp/$/soft-bond/$ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$ s6/comp/$/sound/$@with-code s6/need-to-ordered/$ s6/comp/$/past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$@with-code s6/comp/$/soft-make/$@door-form s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$ s6/comp/$/into-need/$/^0/$ s6/comp/$/into-need/$ s6/comp/$/into-sure/$/^0/$ s6/comp/$/into-sure/$ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$ s6/comp/$/proxy/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$#4 s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/walk-lazy/$#1 s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/walk-lazy/$#2 s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/look-ord/$ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/walk-lazy/$#3 s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ s6/comp/$/cell-sound/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/spread/$ s6/comp/$/whole-of/$ s6/comp/$/run/$/^0/$@both-n0 s6/comp/$/run/$/^0/$@nary-n0 s6/comp/$/run/$/^0/$@mono-n0 s6/comp/$/run/$/^0/$@both-n7 s6/comp/$/run/$/^0/$@nary-n7 s6/comp/$/run/$/^0/$@mono-n7 s6/comp/$/run/$/^0/$@both-cons s6/comp/$/run/$/^0/$@nary-cons s6/comp/$/run/$/^0/$@mono-cons s6/comp/$/run/$/^0/$@both-n10 s6/comp/$/run/$/^0/$@nary-n10 s6/comp/$/run/$/^0/$@mono-n10 s6/comp/$/run/$/^0/$@both-hint-dynamic s6/comp/$/run/$/^0/$@nary-hint-dynamic s6/comp/$/run/$/^0/$@mono-hint-dynamic s6/comp/$/run/$/^0/$@both-n12 s6/comp/$/run/$/^0/$@nary-n12 s6/comp/$/run/$/^0/$@mono-n12 s6/comp/$/run/$/^0/$@both-n4 s6/comp/$/run/$/^0/$@nary-n4 s6/comp/$/run/$/^0/$@mono-n4 s6/comp/$/run/$/^0/$@both-n1 s6/comp/$/run/$/^0/$@nary-n1 s6/comp/$/run/$/^0/$@mono-n1 s6/comp/$/run/$/^0/$@both-n3 s6/comp/$/run/$/^0/$@nary-n3 s6/comp/$/run/$/^0/$@both-n5-pick s6/comp/$/run/$/^0/$@both-n5-done s6/comp/$/run/$/^0/$@both-n5-next s6/comp/$/run/$/^0/$@both-n5 s6/comp/$/run/$/^0/$@nary-n5 s6/comp/$/run/$/^0/$@both-hint-static s6/comp/$/run/$/^0/$@nary-hint-static s6/comp/$/run/$/^0/$@mono-hint-static s6/comp/$/run/$/^0/$@both-call-indirect s6/comp/$/run/$/^0/$@nary-call-indirect s6/comp/$/run/$/^0/$@both-mean-const s6/comp/$/run/$/^0/$@nary-mean-const s6/comp/$/run/$/^0/$@nary-mean-open s6/comp/$/run/$/^0/$@nary-mean s6/comp/$/run/$/^0/$@both-n6-simple s6/comp/$/run/$/^0/$@both-n6 s6/comp/$/run/$/^0/$@nary-n6 s6/comp/$/run/$/^0/$@both-call-pure s6/comp/$/run/$/^0/$@nary-call-pure s6/comp/$/run/$/^0/$@mono-call-pure s6/comp/$/run/$/^0/$@mono-n6 s6/comp/$/run/$/^0/$@mono-n3 s6/comp/$/run/$/^0/$@mono-n5 s6/comp/$/run/$/^0/$@mono-call-indirect s6/comp/$/run/$/^0/$@mono-mean-const s6/comp/$/run/$/^0/$@mono-mean-open s6/comp/$/run/$/^0/$@nary-call-next-nil-noring s6/comp/$/run/$/^0/$@nary-call-next-nil-ring s6/comp/$/run/$/^0/$@nary-call-next-atom s6/comp/$/run/$/^0/$@nary-call-next-cell s6/comp/$/run/$/^0/$@nary-call-done-nil-noring s6/comp/$/run/$/^0/$@nary-call-done-nil-ring s6/comp/$/run/$/^0/$@nary-call-parts-nil-noring s6/comp/$/run/$/^0/$@nary-call-parts-nil-ring s6/comp/$/run/$/^0/$@nary-call-pick-nil-noring s6/comp/$/run/$/^0/$@nary-call-pick-nil-ring s6/comp/$/run/$/^0/$@nary-call-done-atom s6/comp/$/run/$/^0/$@nary-call-done-cell s6/comp/$/run/$/^0/$@nary-call-pick-atom s6/comp/$/run/$/^0/$@nary-call-pick-cell s6/comp/$/run/$/^0/$@nary-n2 s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/run/$/^0/$@mono-call-done-nil-noring s6/comp/$/run/$/^0/$@mono-call-done-nil-ring s6/comp/$/run/$/^0/$@mono-call-parts-nil-noring s6/comp/$/run/$/^0/$@mono-call-parts-nil-ring s6/comp/$/run/$/^0/$@mono-call-done-atom s6/comp/$/run/$/^0/$@mono-call-done-cell s6/comp/$/run/$/^0/$@mono-call-pick-nil-noring s6/comp/$/run/$/^0/$@mono-call-pick-nil-ring s6/comp/$/run/$/^0/$@mono-call-pick-atom s6/comp/$/run/$/^0/$@mono-call-pick-cell s6/comp/$/run/$/^0/$@mono-call-next-nil-noring s6/comp/$/run/$/^0/$@mono-call-next-nil-ring s6/comp/$/run/$/^0/$@mono-call-next-atom s6/comp/$/run/$/^0/$@mono-call-next-cell s6/comp/$/run/$/^0/$@mono-call s6/comp/$/run/$/^0/$@mono-trap s6/comp/$/run/$@mono.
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

theorem row99_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row99/».row.k x) :
    minkR lib gul t x formula99 = nommG lib gul t x «row99/».nomm :=
  (show store.env «row99/».row.f = formula99 from bell99_formula) ▸ «row99/».runs_nomm lib gul t hx

theorem row100_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row100/».row.k x) :
    minkR lib gul t x formula100 = nommG lib gul t x «row100/».nomm :=
  (show store.env «row100/».row.f = formula100 from bell100_formula) ▸ «row100/».runs_nomm lib gul t hx

theorem row104_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row104/».row.k x) :
    minkR lib gul t x formula104 = nommG lib gul t x «row104/».nomm :=
  (show store.env «row104/».row.f = formula104 from bell104_formula) ▸ «row104/».runs_nomm lib gul t hx

theorem row105_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row105/».row.k x) :
    minkR lib gul t x formula105 = nommG lib gul t x «row105/».nomm :=
  (show store.env «row105/».row.f = formula105 from bell105_formula) ▸ «row105/».runs_nomm lib gul t hx

theorem row106_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row106/».row.k x) :
    minkR lib gul t x formula106 = nommG lib gul t x «row106/».nomm :=
  (show store.env «row106/».row.f = formula106 from bell106_formula) ▸ «row106/».runs_nomm lib gul t hx

theorem row107_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row107/».row.k x) :
    minkR lib gul t x formula107 = nommG lib gul t x «row107/».nomm :=
  (show store.env «row107/».row.f = formula107 from bell107_formula) ▸ «row107/».runs_nomm lib gul t hx

theorem row108_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row108/».row.k x) :
    minkR lib gul t x formula108 = nommG lib gul t x «row108/».nomm :=
  (show store.env «row108/».row.f = formula108 from bell108_formula) ▸ «row108/».runs_nomm lib gul t hx

theorem row109_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row109/».row.k x) :
    minkR lib gul t x formula109 = nommG lib gul t x «row109/».nomm :=
  (show store.env «row109/».row.f = formula109 from bell109_formula) ▸ «row109/».runs_nomm lib gul t hx

theorem row110_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row110/».row.k x) :
    minkR lib gul t x formula110 = nommG lib gul t x «row110/».nomm :=
  (show store.env «row110/».row.f = formula110 from bell110_formula) ▸ «row110/».runs_nomm lib gul t hx

theorem row111_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row111/».row.k x) :
    minkR lib gul t x formula111 = nommG lib gul t x «row111/».nomm :=
  (show store.env «row111/».row.f = formula111 from bell111_formula) ▸ «row111/».runs_nomm lib gul t hx

theorem row112_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row112/».row.k x) :
    minkR lib gul t x formula112 = nommG lib gul t x «row112/».nomm :=
  (show store.env «row112/».row.f = formula112 from bell112_formula) ▸ «row112/».runs_nomm lib gul t hx

theorem row210_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row210/».row.k x) :
    minkR lib gul t x formula210 = nommG lib gul t x «row210/».nomm :=
  (show store.env «row210/».row.f = formula210 from bell210_formula) ▸ «row210/».runs_nomm lib gul t hx

theorem row227_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x formula227 = nommG lib gul t x «row227/».nomm :=
  (show store.env «row227/».row.f = formula227 from bell227_formula) ▸ «row227/».runs_nomm lib gul t hx

theorem row228_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row228/».row.k x) :
    minkR lib gul t x formula228 = nommG lib gul t x «row228/».nomm :=
  (show store.env «row228/».row.f = formula228 from bell228_formula) ▸ «row228/».runs_nomm lib gul t hx

theorem row247_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row247/».row.k x) :
    minkR lib gul t x formula247 = nommG lib gul t x «row247/».nomm :=
  (show store.env «row247/».row.f = formula247 from bell247_formula) ▸ «row247/».runs_nomm lib gul t hx

theorem row252_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row252/».row.k x) :
    minkR lib gul t x formula252 = nommG lib gul t x «row252/».nomm :=
  (show store.env «row252/».row.f = formula252 from bell252_formula) ▸ «row252/».runs_nomm lib gul t hx

theorem row267_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row267/».row.k x) :
    minkR lib gul t x formula267 = nommG lib gul t x «row267/».nomm :=
  (show store.env «row267/».row.f = formula267 from bell267_formula) ▸ «row267/».runs_nomm lib gul t hx

theorem row272_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row272/».row.k x) :
    minkR lib gul t x formula272 = nommG lib gul t x «row272/».nomm :=
  (show store.env «row272/».row.f = formula272 from bell272_formula) ▸ «row272/».runs_nomm lib gul t hx

theorem row273_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row273/».row.k x) :
    minkR lib gul t x formula273 = nommG lib gul t x «row273/».nomm :=
  (show store.env «row273/».row.f = formula273 from bell273_formula) ▸ «row273/».runs_nomm lib gul t hx

theorem row274_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row274/».row.k x) :
    minkR lib gul t x formula274 = nommG lib gul t x «row274/».nomm :=
  (show store.env «row274/».row.f = formula274 from bell274_formula) ▸ «row274/».runs_nomm lib gul t hx

theorem row275_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row275/».row.k x) :
    minkR lib gul t x formula275 = nommG lib gul t x «row275/».nomm :=
  (show store.env «row275/».row.f = formula275 from bell275_formula) ▸ «row275/».runs_nomm lib gul t hx

theorem row280_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row280/».row.k x) :
    minkR lib gul t x formula280 = nommG lib gul t x «row280/».nomm :=
  (show store.env «row280/».row.f = formula280 from bell280_formula) ▸ «row280/».runs_nomm lib gul t hx

theorem row281_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row281/».row.k x) :
    minkR lib gul t x formula281 = nommG lib gul t x «row281/».nomm :=
  (show store.env «row281/».row.f = formula281 from bell281_formula) ▸ «row281/».runs_nomm lib gul t hx

theorem row291_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row291/».row.k x) :
    minkR lib gul t x formula291 = nommG lib gul t x «row291/».nomm :=
  (show store.env «row291/».row.f = formula291 from bell291_formula) ▸ «row291/».runs_nomm lib gul t hx

theorem row299_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row299/».row.k x) :
    minkR lib gul t x formula299 = nommG lib gul t x «row299/».nomm :=
  (show store.env «row299/».row.f = formula299 from bell299_formula) ▸ «row299/».runs_nomm lib gul t hx

theorem row300_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row300/».row.k x) :
    minkR lib gul t x formula300 = nommG lib gul t x «row300/».nomm :=
  (show store.env «row300/».row.f = formula300 from bell300_formula) ▸ «row300/».runs_nomm lib gul t hx

theorem row302_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row302/».row.k x) :
    minkR lib gul t x formula302 = nommG lib gul t x «row302/».nomm :=
  (show store.env «row302/».row.f = formula302 from bell302_formula) ▸ «row302/».runs_nomm lib gul t hx

theorem row304_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row304/».row.k x) :
    minkR lib gul t x formula304 = nommG lib gul t x «row304/».nomm :=
  (show store.env «row304/».row.f = formula304 from bell304_formula) ▸ «row304/».runs_nomm lib gul t hx

theorem row311_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row311/».row.k x) :
    minkR lib gul t x formula311 = nommG lib gul t x «row311/».nomm :=
  (show store.env «row311/».row.f = formula311 from bell311_formula) ▸ «row311/».runs_nomm lib gul t hx

theorem row313_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row313/».row.k x) :
    minkR lib gul t x formula313 = nommG lib gul t x «row313/».nomm :=
  (show store.env «row313/».row.f = formula313 from bell313_formula) ▸ «row313/».runs_nomm lib gul t hx

theorem row318_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row318/».row.k x) :
    minkR lib gul t x formula318 = nommG lib gul t x «row318/».nomm :=
  (show store.env «row318/».row.f = formula318 from bell318_formula) ▸ «row318/».runs_nomm lib gul t hx

theorem row319_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x formula319 = nommG lib gul t x «row319/».nomm :=
  (show store.env «row319/».row.f = formula319 from bell319_formula) ▸ «row319/».runs_nomm lib gul t hx

theorem row323_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row323/».row.k x) :
    minkR lib gul t x formula323 = nommG lib gul t x «row323/».nomm :=
  (show store.env «row323/».row.f = formula323 from bell323_formula) ▸ «row323/».runs_nomm lib gul t hx

theorem row326_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row326/».row.k x) :
    minkR lib gul t x formula326 = nommG lib gul t x «row326/».nomm :=
  (show store.env «row326/».row.f = formula326 from bell326_formula) ▸ «row326/».runs_nomm lib gul t hx

theorem row337_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row337/».row.k x) :
    minkR lib gul t x formula337 = nommG lib gul t x «row337/».nomm :=
  (show store.env «row337/».row.f = formula337 from bell337_formula) ▸ «row337/».runs_nomm lib gul t hx

theorem row342_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row342/».row.k x) :
    minkR lib gul t x formula342 = nommG lib gul t x «row342/».nomm :=
  (show store.env «row342/».row.f = formula342 from bell342_formula) ▸ «row342/».runs_nomm lib gul t hx

theorem row345_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row345/».row.k x) :
    minkR lib gul t x formula345 = nommG lib gul t x «row345/».nomm :=
  (show store.env «row345/».row.f = formula345 from bell345_formula) ▸ «row345/».runs_nomm lib gul t hx

theorem row347_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row347/».row.k x) :
    minkR lib gul t x formula347 = nommG lib gul t x «row347/».nomm :=
  (show store.env «row347/».row.f = formula347 from bell347_formula) ▸ «row347/».runs_nomm lib gul t hx

theorem row352_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row352/».row.k x) :
    minkR lib gul t x formula352 = nommG lib gul t x «row352/».nomm :=
  (show store.env «row352/».row.f = formula352 from bell352_formula) ▸ «row352/».runs_nomm lib gul t hx

theorem row353_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row353/».row.k x) :
    minkR lib gul t x formula353 = nommG lib gul t x «row353/».nomm :=
  (show store.env «row353/».row.f = formula353 from bell353_formula) ▸ «row353/».runs_nomm lib gul t hx

theorem row359_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row359/».row.k x) :
    minkR lib gul t x formula359 = nommG lib gul t x «row359/».nomm :=
  (show store.env «row359/».row.f = formula359 from bell359_formula) ▸ «row359/».runs_nomm lib gul t hx

theorem row360_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row360/».row.k x) :
    minkR lib gul t x formula360 = nommG lib gul t x «row360/».nomm :=
  (show store.env «row360/».row.f = formula360 from bell360_formula) ▸ «row360/».runs_nomm lib gul t hx

theorem row362_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row362/».row.k x) :
    minkR lib gul t x formula362 = nommG lib gul t x «row362/».nomm :=
  (show store.env «row362/».row.f = formula362 from bell362_formula) ▸ «row362/».runs_nomm lib gul t hx

theorem row371_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row371/».row.k x) :
    minkR lib gul t x formula371 = nommG lib gul t x «row371/».nomm :=
  (show store.env «row371/».row.f = formula371 from bell371_formula) ▸ «row371/».runs_nomm lib gul t hx

theorem row373_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row373/».row.k x) :
    minkR lib gul t x formula373 = nommG lib gul t x «row373/».nomm :=
  (show store.env «row373/».row.f = formula373 from bell373_formula) ▸ «row373/».runs_nomm lib gul t hx

theorem row374_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row374/».row.k x) :
    minkR lib gul t x formula374 = nommG lib gul t x «row374/».nomm :=
  (show store.env «row374/».row.f = formula374 from bell374_formula) ▸ «row374/».runs_nomm lib gul t hx

theorem row377_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row377/».row.k x) :
    minkR lib gul t x formula377 = nommG lib gul t x «row377/».nomm :=
  (show store.env «row377/».row.f = formula377 from bell377_formula) ▸ «row377/».runs_nomm lib gul t hx

theorem row378_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row378/».row.k x) :
    minkR lib gul t x formula378 = nommG lib gul t x «row378/».nomm :=
  (show store.env «row378/».row.f = formula378 from bell378_formula) ▸ «row378/».runs_nomm lib gul t hx

theorem row380_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row380/».row.k x) :
    minkR lib gul t x formula380 = nommG lib gul t x «row380/».nomm :=
  (show store.env «row380/».row.f = formula380 from bell380_formula) ▸ «row380/».runs_nomm lib gul t hx

theorem row389_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row389/».row.k x) :
    minkR lib gul t x formula389 = nommG lib gul t x «row389/».nomm :=
  (show store.env «row389/».row.f = formula389 from bell389_formula) ▸ «row389/».runs_nomm lib gul t hx

theorem formula0_fold : Pill.comp.add_ops.battery = formula0 := rfl
theorem formula1_fold : Pill.comp.emir.battery = formula1 := rfl
theorem formula2_fold : Pill.comp.emit.battery = formula2 := rfl
theorem formula3_fold : Pill.comp.bomb.battery = formula3 := rfl
theorem formula4_fold : (C (A 8) x794) = formula4 := rfl
theorem formula7_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x787) (C (C (A 0) (A 5)) (C (A 0) (A 59)))))))) = formula7 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 8) x788) x790)) = formula9 := rfl
theorem formula5_fold : (C (A 8) x798) = formula5 := rfl
theorem formula6_fold : x799 = formula6 := rfl
theorem formula20_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x804 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula20 := rfl
theorem formula213_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x783))))) = formula213 := rfl
theorem formula215_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x803)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31)))))))) = formula215 := rfl
theorem formula8_fold : (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) Pill.nh8ab6a7fef1cc)) Pill.comp.hc5808a113229))) = formula8 := rfl
theorem formula216_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.nhba470cdef286 (C (A 6) (C x805 (C (C (A 0) (A 119)) (C (A 7) Pill.nhec2909652873)))))))) = formula216 := rfl
theorem formula218_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x815))))) (C (A 0) (A 2)))))))) = formula218 := rfl
theorem formula219_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 268435455)))) Pill.nh309eabe7429b)) (C (A 6) (C (C (A 0) (A 8)) x818)))))) = formula219 := rfl
theorem formula222_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) x814)) = formula222 := rfl
theorem formula225_fold : (C (A 8) x807) = formula225 := rfl
theorem formula10_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 5588) (C (A 0) (A 15)))) Pill.comp.h8db95583458a))) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1006))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) x4))) = formula11 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 0) (A 4094)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) x819))) (C (A 0) (A 2)))))))))) = formula12 := rfl
theorem formula13_fold : (C (A 8) x2) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x821))))) Pill.comp.hbc3df32630ef)) = formula14 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 8) (C (C (A 7) x822) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula15 := rfl
theorem formula112_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula112 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x804 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula16 := rfl
theorem formula107_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula107 := rfl
theorem formula111_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula111 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x804 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula17 := rfl
theorem formula110_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula110 := rfl
theorem formula18_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x804 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula18 := rfl
theorem formula109_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula109 := rfl
theorem formula19_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x804 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula19 := rfl
theorem formula108_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula108 := rfl
theorem formula106_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula106 := rfl
theorem formula21_fold : (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef)) = formula22 := rfl
theorem formula23_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x826)))))))))) = formula23 := rfl
theorem formula24_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x828))) (C (A 0) (A 0))))) = formula24 := rfl
theorem formula25_fold : (C (A 6) (C (C (A 9) (C (A 96234) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) x831)))) = formula25 := rfl
theorem formula26_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x835)))) = formula26 := rfl
theorem formula27_fold : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x835))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula27 := rfl
theorem formula28_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6))))) = formula28 := rfl
theorem formula29_fold : (C (A 7) x842) = formula29 := rfl
theorem formula30_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c)) = formula30 := rfl
theorem formula31_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23926) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 232)) (C (A 0) (A 236)))) (C (A 0) (A 2)))))))))) (C (A 7) x844))))) = formula31 := rfl
theorem formula32_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x845))))))))))) = formula32 := rfl
theorem formula33_fold : Pill.comp.must.battery = formula33 := rfl
theorem formula34_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x847)) = formula34 := rfl
theorem formula35_fold : Pill.comp.split_need.battery = formula35 := rfl
theorem formula36_fold : (C (A 6) x857) = formula36 := rfl
theorem formula37_fold : (C (A 7) x858) = formula37 := rfl
theorem formula38_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x859)) = formula38 := rfl
theorem formula39_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.hbaa7659d2865))) = formula39 := rfl
theorem formula105_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula105 := rfl
theorem formula40_fold : (C (A 6) x228) = formula40 := rfl
theorem formula41_fold : Pill.comp.split_sure.battery = formula41 := rfl
theorem formula42_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x863)) = formula42 := rfl
theorem formula43_fold : Pill.comp.set_tag.battery = formula43 := rfl
theorem formula44_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1439734) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x864) (C (C (A 0) (A 56)) (C (A 0) (A 5))))))))))) = formula44 := rfl
theorem formula45_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x876))))) = formula45 := rfl
theorem formula46_fold : (C (A 8) Pill.comp.h3a27b960be0b) = formula46 := rfl
theorem formula47_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x877))) = formula47 := rfl
theorem formula48_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) x884))))) = formula48 := rfl
theorem formula49_fold : Pill.comp.from_sure.battery = formula49 := rfl
theorem formula50_fold : (C (A 8) x885) = formula50 := rfl
theorem formula51_fold : Pill.comp.from.battery = formula51 := rfl
theorem formula52_fold : (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0)))))) = formula52 := rfl
theorem formula53_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x887))))))) = formula53 := rfl
theorem formula54_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x899))))))) = formula54 := rfl
theorem formula55_fold : (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x900 (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula55 := rfl
theorem formula56_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C Pill.comp.h519e5586835b (C (A 6) x908))))))) = formula56 := rfl
theorem formula57_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x909)) = formula57 := rfl
theorem formula58_fold : (C (A 8) (C (C (A 9) (C (A 24542) (C (A 0) (A 15)))) Pill.comp.hfbe169f1d98a)) = formula58 := rfl
theorem formula59_fold : (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 1)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 31)))))) (C (A 7) x271))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x274)))))))) = formula59 := rfl
theorem formula60_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) (C (C (C (A 0) (A 118)) (C (A 0) (A 62))) (C (A 6) x269)))) = formula60 := rfl
theorem formula61_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula61 := rfl
theorem formula62_fold : (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x264)))) = formula62 := rfl
theorem formula63_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula63 := rfl
theorem formula64_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x250))) = formula64 := rfl
theorem formula65_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x910))))) = formula65 := rfl
theorem formula66_fold : (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) x911))) (C (A 0) (A 2))))))))) (C (A 0) (A 30)))) = formula66 := rfl
theorem formula67_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x196)))) = formula67 := rfl
theorem formula69_fold : (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (A 1) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C Pill.nhed2e9afe1c92 (C (A 6) x921)))))))))) = formula69 := rfl
theorem formula104_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) x918)))) = formula104 := rfl
theorem formula70_fold : (C (A 6) x132) = formula70 := rfl
theorem formula71_fold : (C (A 6) x310) = formula71 := rfl
theorem formula72_fold : (C (A 6) x927) = formula72 := rfl
theorem formula73_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x928) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula73 := rfl
theorem formula74_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x128) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula74 := rfl
theorem formula75_fold : Pill.safe_nomm.battery = formula75 := rfl
theorem formula76_fold : Pill.safe_fol_fol.battery = formula76 := rfl
theorem formula77_fold : (C (A 8) (C (C (A 0) (A 103)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x929) (C (A 7) x936))))))) = formula77 := rfl
theorem formula78_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x938)))) = formula78 := rfl
theorem formula252_fold : (C (A 8) (C x937 (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula252 := rfl
theorem formula79_fold : (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) = formula79 := rfl
theorem formula80_fold : (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30)))) = formula80 := rfl
theorem formula81_fold : Pill.comp.h339ea2e68ca4 = formula81 := rfl
theorem formula82_fold : (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) x942))) = formula82 := rfl
theorem formula83_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 31742)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C x943 x945)))))))) = formula83 := rfl
theorem formula84_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x949)) = formula84 := rfl
theorem formula85_fold : (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))))))))) x956)) = formula85 := rfl
theorem formula100_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 6) x950) (C (A 6) x955)))))) = formula100 := rfl
theorem formula86_fold : (C (A 8) (C (C (A 9) (C (A 11182) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2)))))))) = formula86 := rfl
theorem formula87_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x958))))) = formula87 := rfl
theorem formula99_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x958))) = formula99 := rfl
theorem formula88_fold : (C (A 6) x962) = formula88 := rfl
theorem formula89_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f))) = formula89 := rfl
theorem formula90_fold : x964 = formula90 := rfl
theorem formula91_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) x964) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula91 := rfl
theorem formula92_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 7107698)) (C (C (A 0) (A 6)) (C (A 0) (A 60)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1)))))))))))) = formula92 := rfl
theorem formula93_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) x965))) = formula93 := rfl
theorem formula94_fold : (C (A 6) x972) = formula94 := rfl
theorem formula122_fold : Pill.comp.split.battery = formula122 := rfl
theorem formula147_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x967))) = formula147 := rfl
theorem formula95_fold : (C (A 6) x977) = formula95 := rfl
theorem formula96_fold : (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) Pill.comp.hcd5228ba280b)) = formula96 := rfl
theorem formula98_fold : (C (A 6) x982) = formula98 := rfl
theorem formula118_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 89963) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x1007)) = formula118 := rfl
theorem formula133_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x1006))))))))) = formula133 := rfl
theorem formula134_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 228))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 6) x979)))) = formula134 := rfl
theorem formula151_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hbf9ef5fdb513))) = formula151 := rfl
theorem formula153_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 45039) (C (A 0) (A 127)))) Pill.comp.h718d5d81c994)) x996)) (C (A 0) (A 0))))) = formula153 := rfl
theorem formula171_fold : (C (A 6) x983) = formula171 := rfl
theorem formula176_fold : (C (A 8) (C (C (A 10) (C (C (A 2) (C (A 1) (C (C (A 1701736302) (A 0)) (A 0)))) (C (A 0) (A 50)))) (C (A 8) x999))) = formula176 := rfl
theorem formula180_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 222))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) Pill.comp.hc03c49321189))))) (C (A 0) (A 0))))) = formula180 := rfl
theorem formula97_fold : (C (A 8) (C (C (A 1) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) (C (C (C (A 0) (A 118)) (C (A 0) (A 62))) (C (A 6) x269)))) x275)) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) = formula97 := rfl
theorem formula113_fold : (C (A 6) (C (C (A 6) x233) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x234)))))))))) = formula113 := rfl
theorem formula114_fold : (C (A 6) x1010) = formula114 := rfl
theorem formula115_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x1010)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula115 := rfl
theorem formula116_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x1013) (C (A 6) (C Pill.nhefb8398fa752 x1014))))))) = formula116 := rfl
theorem formula261_fold : (C (A 6) x1012) = formula261 := rfl
theorem formula117_fold : (C (A 8) x1016) = formula117 := rfl
theorem formula119_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.hee3f3036228f)) x1019)) = formula119 := rfl
theorem formula120_fold : (C (A 6) x1024) = formula120 := rfl
theorem formula121_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x1026))) = formula121 := rfl
theorem formula197_fold : (C (A 8) x1029) = formula197 := rfl
theorem formula198_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x1028))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula198 := rfl
theorem formula123_fold : (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 4095)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 4095)))) Pill.comp.ha96cc1666cc0))))) = formula123 := rfl
theorem formula124_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x1031) (C (A 8) Pill.comp.he7b8a6bab21b)))) = formula124 := rfl
theorem formula125_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x1032))))) = formula125 := rfl
theorem formula126_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 0) (A 0)) Pill.comp.hcc611df5b68e))) = formula126 := rfl
theorem formula127_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x1033) (C (A 0) (A 2)))))))) Pill.comp.h07c05d379bd2)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x1034))))) = formula127 := rfl
theorem formula128_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x1035)))))) = formula128 := rfl
theorem formula129_fold : (C (A 6) x1036) = formula129 := rfl
theorem formula130_fold : (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (A 0) (A 254)) (C (A 0) (A 6))) (C (A 0) (A 16382))) (C (A 6) x1041)))) = formula130 := rfl
theorem formula131_fold : (C (A 6) x1042) = formula131 := rfl
theorem formula132_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x1002))) = formula132 := rfl
theorem formula200_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x1028))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula200 := rfl
theorem formula135_fold : (C (A 6) (C (C (A 9) (C (A 96234) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x1044)))))) = formula135 := rfl
theorem formula136_fold : (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula136 := rfl
theorem formula267_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula267 := rfl
theorem formula137_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x1046))))))))) = formula137 := rfl
theorem formula138_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x1056))))) = formula138 := rfl
theorem formula139_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x1056)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula139 := rfl
theorem formula140_fold : (C (A 7) (C (C (A 8) x1059) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1)))))) = formula140 := rfl
theorem formula141_fold : x1058 = formula141 := rfl
theorem formula150_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x1068) (C (A 0) (A 0))))))))) = formula150 := rfl
theorem formula142_fold : x1058 = formula142 := rfl
theorem formula152_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x1078))) = formula152 := rfl
theorem formula143_fold : x1058 = formula143 := rfl
theorem formula175_fold : (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x1084))) = formula175 := rfl
theorem formula144_fold : x1058 = formula144 := rfl
theorem formula145_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x1090))) (C (A 0) (A 0))))))))) = formula145 := rfl
theorem formula146_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x1092))))))) = formula146 := rfl
theorem formula148_fold : (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 8) x1094) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 244)))) (C (C (A 6) (C Pill.comp.ha5658211f050 x1095)) (C (A 11) x1099)))))))) = formula148 := rfl
theorem formula149_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x1065))))) = formula149 := rfl
theorem formula154_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x1100) (C (A 8) x1102)))))) = formula154 := rfl
theorem formula155_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x1103)) = formula155 := rfl
theorem formula156_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x1104))))) = formula156 := rfl
theorem formula157_fold : (C (A 6) x1107) = formula157 := rfl
theorem formula158_fold : Pill.comp.copy_tag.battery = formula158 := rfl
theorem formula159_fold : (C (A 6) x1108) = formula159 := rfl
theorem formula160_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x1125))))) (C (A 0) (A 0))))) = formula160 := rfl
theorem formula162_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x1109) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x1110))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x1117)))))))) = formula162 := rfl
theorem formula161_fold : (C (A 6) x1132) = formula161 := rfl
theorem formula163_fold : (C (A 6) (C (C (A 6) (C Pill.comp.h339ea2e68ca4 (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x1134)) = formula163 := rfl
theorem formula164_fold : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) x1135))) = formula164 := rfl
theorem formula165_fold : (C (A 6) x1144) = formula165 := rfl
theorem formula272_fold : (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)) = formula272 := rfl
theorem formula273_fold : (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 31)))) (C (A 9) x1136))) = formula273 := rfl
theorem formula274_fold : (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)) = formula274 := rfl
theorem formula275_fold : (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh5fbc88c5dfb2)) = formula275 := rfl
theorem formula166_fold : (C (A 8) (C (C (A 9) (C (A 719530) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C x1145 (C (A 0) (A 2)))))))) = formula166 := rfl
theorem formula167_fold : (C (A 8) x1147) = formula167 := rfl
theorem formula168_fold : (C (A 6) x1149) = formula168 := rfl
theorem formula169_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x1150)))))))))) = formula169 := rfl
theorem formula170_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x1151))))))) = formula170 := rfl
theorem formula172_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 119)) Pill.comp.h6888b5ca7474))) = formula172 := rfl
theorem formula173_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 Pill.comp.h60a44511611d))))) = formula173 := rfl
theorem formula174_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x1158)))) = formula174 := rfl
theorem formula177_fold : (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula177 := rfl
theorem formula178_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x1160)))))) = formula178 := rfl
theorem formula179_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x1162)))))) = formula179 := rfl
theorem formula210_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula210 := rfl
theorem formula257_fold : (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x1169)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula257 := rfl
theorem formula328_fold : (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5)))))))))) = formula328 := rfl
theorem formula329_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d))))) = formula329 := rfl
theorem formula330_fold : (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5)))))))))) = formula330 := rfl
theorem formula353_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) = formula353 := rfl
theorem formula280_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula280 := rfl
theorem formula374_fold : (C (A 8) (C (C (A 1) (C (A 6) x432)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula374 := rfl
theorem formula304_fold : (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x801) Pill.comp.hbc3df32630ef)) = formula304 := rfl
theorem formula378_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula378 := rfl
theorem formula379_fold : (C (A 8) (C (C (A 8) x1173) Pill.comp.hbc3df32630ef)) = formula379 := rfl
theorem formula380_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula380 := rfl
theorem formula311_fold : (C (A 9) (C (A 97710) (C (A 0) (A 511)))) = formula311 := rfl
theorem formula393_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x71) Pill.comp.h50171f255803)))))) (C (A 0) (A 2)))))))) = formula393 := rfl
theorem formula342_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula342 := rfl
theorem formula345_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula345 := rfl
theorem formula403_fold : (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) = formula403 := rfl
theorem formula407_fold : (C (A 8) x130) = formula407 := rfl
theorem formula359_fold : (C (A 6) x1175) = formula359 := rfl
theorem formula360_fold : (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef (C (A 6) (C Pill.nh3c8e7557d37d (C (C (A 6) (C Pill.nhbbcaca505966 x1011)) (C (A 0) (A 0))))))))) = formula360 := rfl
theorem formula362_fold : (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula362 := rfl
theorem formula410_fold : (C (A 6) x432) = formula410 := rfl
theorem formula412_fold : (C (A 6) (C Pill.nh90a21972b4da (C (C (A 0) (A 13)) (C (A 7) (C (C (A 8) (C (C (A 1) Pill.nh842033b18d94) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 3))))))) = formula412 := rfl
theorem formula16_canon : formula16 = formula20 := rfl
theorem formula17_canon : formula17 = formula20 := rfl
theorem formula18_canon : formula18 = formula20 := rfl
theorem formula19_canon : formula19 = formula20 := rfl
theorem formula27_fold_nested : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula26) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula27 := rfl
theorem formula87_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula99)) = formula87 := rfl
theorem formula91_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula90) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula91 := rfl
theorem formula97_fold_nested : (C (A 8) (C (C (A 1) (C formula60 x275)) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) = formula97 := rfl
theorem formula115_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) formula114) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula115 := rfl
theorem formula139_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula138) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula139 := rfl
theorem formula163_fold_nested : (C (A 6) (C (C (A 6) (C formula81 (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x1134)) = formula163 := rfl
theorem formula374_fold_nested : (C (A 8) (C (C (A 1) formula410) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula374 := rfl

end Gen.RunTrap
end Link
end Formalization
