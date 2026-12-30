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
import proofs.Link.Run.SoftFrom
import proofs.Link.Support.SfForm
import proofs.Link.Library.SpinArm
import proofs.Link.Run.SpinSplit
import proofs.Link.Hoon.TreapMap
import proofs.Link.Molds.Goal
import proofs.Link.Molds.Bell
import proofs.Link.Molds.Nomm
import proofs.Link.Molds.Sock
import proofs.Link.Molds.Jmp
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
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s7/need/$ s7/lazy-way/$ s15/set/$/^0/$#4 s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-ent-if/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/hinted/$ s6/need-soft/$ s6/none-equivalent/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-name/$@door-form s6/comp/$/soft-bond/$ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$ s6/comp/$/sound/$@with-code s6/need-to-ordered/$ s6/comp/$/past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$@with-code s6/comp/$/soft-make/$@door-form s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$ s6/comp/$/into-need/$/^0/$ s6/comp/$/into-need/$ s6/comp/$/into-sure/$/^0/$ s6/comp/$/into-sure/$ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$ s6/comp/$/proxy/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$#4 s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/walk-lazy/$#2 s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/walk-lazy/$#1 s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/look-ord/$ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/walk-lazy/$#3 s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ s6/comp/$/cell-sound/$ s6/comp/$/run/$/^0/$@both-n0 s6/comp/$/run/$/^0/$@both-cons s6/comp/$/run/$/^0/$@both-n10 s6/comp/$/run/$/^0/$@both-hint-dynamic s6/comp/$/run/$/^0/$@both-n12 s6/comp/$/run/$/^0/$@both-n4 s6/comp/$/run/$/^0/$@both-n1 s6/comp/$/run/$/^0/$@both-n3 s6/comp/$/run/$/^0/$@both-n5-pick s6/comp/$/run/$/^0/$@both-n5-done s6/comp/$/run/$/^0/$@both-n5-next s6/comp/$/run/$/^0/$@both-n5 s6/comp/$/run/$/^0/$@both-hint-static s6/comp/$/run/$/^0/$@both-call-indirect s6/comp/$/run/$/^0/$@both-mean-const s6/comp/$/run/$/^0/$@both-n6-simple s6/comp/$/run/$/^0/$@both-n6 s6/comp/$/run/$/^0/$@both-call-pure s6/comp/$/run/$/^0/$@entry-mean-nary s6/comp/$/run/$/^0/$@entry-mean-mono.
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

theorem row153_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row153/».row.k x) :
    minkR lib gul t x formula153 = nommG lib gul t x «row153/».nomm :=
  (show store.env «row153/».row.f = formula153 from bell153_formula) ▸ «row153/».runs_nomm lib gul t hx

theorem row155_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row155/».row.k x) :
    minkR lib gul t x formula155 = nommG lib gul t x «row155/».nomm :=
  (show store.env «row155/».row.f = formula155 from bell155_formula) ▸ «row155/».runs_nomm lib gul t hx

theorem row156_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row156/».row.k x) :
    minkR lib gul t x formula156 = nommG lib gul t x «row156/».nomm :=
  (show store.env «row156/».row.f = formula156 from bell156_formula) ▸ «row156/».runs_nomm lib gul t hx

theorem row158_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row158/».row.k x) :
    minkR lib gul t x formula158 = nommG lib gul t x «row158/».nomm :=
  (show store.env «row158/».row.f = formula158 from bell158_formula) ▸ «row158/».runs_nomm lib gul t hx

theorem row159_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row159/».row.k x) :
    minkR lib gul t x formula159 = nommG lib gul t x «row159/».nomm :=
  (show store.env «row159/».row.f = formula159 from bell159_formula) ▸ «row159/».runs_nomm lib gul t hx

theorem row160_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row160/».row.k x) :
    minkR lib gul t x formula160 = nommG lib gul t x «row160/».nomm :=
  (show store.env «row160/».row.f = formula160 from bell160_formula) ▸ «row160/».runs_nomm lib gul t hx

theorem row161_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row161/».row.k x) :
    minkR lib gul t x formula161 = nommG lib gul t x «row161/».nomm :=
  (show store.env «row161/».row.f = formula161 from bell161_formula) ▸ «row161/».runs_nomm lib gul t hx

theorem row162_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row162/».row.k x) :
    minkR lib gul t x formula162 = nommG lib gul t x «row162/».nomm :=
  (show store.env «row162/».row.f = formula162 from bell162_formula) ▸ «row162/».runs_nomm lib gul t hx

theorem row163_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row163/».row.k x) :
    minkR lib gul t x formula163 = nommG lib gul t x «row163/».nomm :=
  (show store.env «row163/».row.f = formula163 from bell163_formula) ▸ «row163/».runs_nomm lib gul t hx

theorem row164_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row164/».row.k x) :
    minkR lib gul t x formula164 = nommG lib gul t x «row164/».nomm :=
  (show store.env «row164/».row.f = formula164 from bell164_formula) ▸ «row164/».runs_nomm lib gul t hx

theorem row165_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row165/».row.k x) :
    minkR lib gul t x formula165 = nommG lib gul t x «row165/».nomm :=
  (show store.env «row165/».row.f = formula165 from bell165_formula) ▸ «row165/».runs_nomm lib gul t hx

theorem row166_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row166/».row.k x) :
    minkR lib gul t x formula166 = nommG lib gul t x «row166/».nomm :=
  (show store.env «row166/».row.f = formula166 from bell166_formula) ▸ «row166/».runs_nomm lib gul t hx

theorem row193_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row193/».row.k x) :
    minkR lib gul t x formula193 = nommG lib gul t x «row193/».nomm :=
  (show store.env «row193/».row.f = formula193 from bell193_formula) ▸ «row193/».runs_nomm lib gul t hx

theorem row221_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row221/».row.k x) :
    minkR lib gul t x formula221 = nommG lib gul t x «row221/».nomm :=
  (show store.env «row221/».row.f = formula221 from bell221_formula) ▸ «row221/».runs_nomm lib gul t hx

theorem row227_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x formula227 = nommG lib gul t x «row227/».nomm :=
  (show store.env «row227/».row.f = formula227 from bell227_formula) ▸ «row227/».runs_nomm lib gul t hx

theorem row242_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row242/».row.k x) :
    minkR lib gul t x formula242 = nommG lib gul t x «row242/».nomm :=
  (show store.env «row242/».row.f = formula242 from bell242_formula) ▸ «row242/».runs_nomm lib gul t hx

theorem row243_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row243/».row.k x) :
    minkR lib gul t x formula243 = nommG lib gul t x «row243/».nomm :=
  (show store.env «row243/».row.f = formula243 from bell243_formula) ▸ «row243/».runs_nomm lib gul t hx

theorem row244_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row244/».row.k x) :
    minkR lib gul t x formula244 = nommG lib gul t x «row244/».nomm :=
  (show store.env «row244/».row.f = formula244 from bell244_formula) ▸ «row244/».runs_nomm lib gul t hx

theorem row245_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row245/».row.k x) :
    minkR lib gul t x formula245 = nommG lib gul t x «row245/».nomm :=
  (show store.env «row245/».row.f = formula245 from bell245_formula) ▸ «row245/».runs_nomm lib gul t hx

theorem row250_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row250/».row.k x) :
    minkR lib gul t x formula250 = nommG lib gul t x «row250/».nomm :=
  (show store.env «row250/».row.f = formula250 from bell250_formula) ▸ «row250/».runs_nomm lib gul t hx

theorem row252_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row252/».row.k x) :
    minkR lib gul t x formula252 = nommG lib gul t x «row252/».nomm :=
  (show store.env «row252/».row.f = formula252 from bell252_formula) ▸ «row252/».runs_nomm lib gul t hx

theorem row262_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row262/».row.k x) :
    minkR lib gul t x formula262 = nommG lib gul t x «row262/».nomm :=
  (show store.env «row262/».row.f = formula262 from bell262_formula) ▸ «row262/».runs_nomm lib gul t hx

theorem row270_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row270/».row.k x) :
    minkR lib gul t x formula270 = nommG lib gul t x «row270/».nomm :=
  (show store.env «row270/».row.f = formula270 from bell270_formula) ▸ «row270/».runs_nomm lib gul t hx

theorem row271_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row271/».row.k x) :
    minkR lib gul t x formula271 = nommG lib gul t x «row271/».nomm :=
  (show store.env «row271/».row.f = formula271 from bell271_formula) ▸ «row271/».runs_nomm lib gul t hx

theorem row273_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row273/».row.k x) :
    minkR lib gul t x formula273 = nommG lib gul t x «row273/».nomm :=
  (show store.env «row273/».row.f = formula273 from bell273_formula) ▸ «row273/».runs_nomm lib gul t hx

theorem row278_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row278/».row.k x) :
    minkR lib gul t x formula278 = nommG lib gul t x «row278/».nomm :=
  (show store.env «row278/».row.f = formula278 from bell278_formula) ▸ «row278/».runs_nomm lib gul t hx

theorem row292_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row292/».row.k x) :
    minkR lib gul t x formula292 = nommG lib gul t x «row292/».nomm :=
  (show store.env «row292/».row.f = formula292 from bell292_formula) ▸ «row292/».runs_nomm lib gul t hx

theorem row300_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row300/».row.k x) :
    minkR lib gul t x formula300 = nommG lib gul t x «row300/».nomm :=
  (show store.env «row300/».row.f = formula300 from bell300_formula) ▸ «row300/».runs_nomm lib gul t hx

theorem row305_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row305/».row.k x) :
    minkR lib gul t x formula305 = nommG lib gul t x «row305/».nomm :=
  (show store.env «row305/».row.f = formula305 from bell305_formula) ▸ «row305/».runs_nomm lib gul t hx

theorem row308_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row308/».row.k x) :
    minkR lib gul t x formula308 = nommG lib gul t x «row308/».nomm :=
  (show store.env «row308/».row.f = formula308 from bell308_formula) ▸ «row308/».runs_nomm lib gul t hx

theorem row310_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row310/».row.k x) :
    minkR lib gul t x formula310 = nommG lib gul t x «row310/».nomm :=
  (show store.env «row310/».row.f = formula310 from bell310_formula) ▸ «row310/».runs_nomm lib gul t hx

theorem row315_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row315/».row.k x) :
    minkR lib gul t x formula315 = nommG lib gul t x «row315/».nomm :=
  (show store.env «row315/».row.f = formula315 from bell315_formula) ▸ «row315/».runs_nomm lib gul t hx

theorem row316_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row316/».row.k x) :
    minkR lib gul t x formula316 = nommG lib gul t x «row316/».nomm :=
  (show store.env «row316/».row.f = formula316 from bell316_formula) ▸ «row316/».runs_nomm lib gul t hx

theorem row319_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x formula319 = nommG lib gul t x «row319/».nomm :=
  (show store.env «row319/».row.f = formula319 from bell319_formula) ▸ «row319/».runs_nomm lib gul t hx

theorem row320_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row320/».row.k x) :
    minkR lib gul t x formula320 = nommG lib gul t x «row320/».nomm :=
  (show store.env «row320/».row.f = formula320 from bell320_formula) ▸ «row320/».runs_nomm lib gul t hx

theorem row321_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row321/».row.k x) :
    minkR lib gul t x formula321 = nommG lib gul t x «row321/».nomm :=
  (show store.env «row321/».row.f = formula321 from bell321_formula) ▸ «row321/».runs_nomm lib gul t hx

theorem row327_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row327/».row.k x) :
    minkR lib gul t x formula327 = nommG lib gul t x «row327/».nomm :=
  (show store.env «row327/».row.f = formula327 from bell327_formula) ▸ «row327/».runs_nomm lib gul t hx

theorem row333_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row333/».row.k x) :
    minkR lib gul t x formula333 = nommG lib gul t x «row333/».nomm :=
  (show store.env «row333/».row.f = formula333 from bell333_formula) ▸ «row333/».runs_nomm lib gul t hx

theorem row335_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row335/».row.k x) :
    minkR lib gul t x formula335 = nommG lib gul t x «row335/».nomm :=
  (show store.env «row335/».row.f = formula335 from bell335_formula) ▸ «row335/».runs_nomm lib gul t hx

theorem row336_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row336/».row.k x) :
    minkR lib gul t x formula336 = nommG lib gul t x «row336/».nomm :=
  (show store.env «row336/».row.f = formula336 from bell336_formula) ▸ «row336/».runs_nomm lib gul t hx

theorem formula0_fold : Pill.comp.add_ops.battery = formula0 := rfl
theorem formula1_fold : Pill.comp.emir.battery = formula1 := rfl
theorem formula2_fold : Pill.comp.emit.battery = formula2 := rfl
theorem formula3_fold : Pill.comp.bomb.battery = formula3 := rfl
theorem formula4_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 30))) (C (A 8) x568)))) = formula4 := rfl
theorem formula5_fold : (C (A 8) x561) = formula5 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) x565)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula9 := rfl
theorem formula198_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x571)))))) = formula198 := rfl
theorem formula199_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C Pill.nh504f2bd98022 (C (A 0) (A 29)))))) (C (A 0) (A 2)))))))) (C (A 7) x576))) = formula199 := rfl
theorem formula6_fold : (C (A 8) x591) = formula6 := rfl
theorem formula200_fold : (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x585))) = formula200 := rfl
theorem formula201_fold : (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x586) (C (A 0) (A 2)))))))) = formula201 := rfl
theorem formula7_fold : (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 1)) Pill.nh58aecfc9630f)))))) = formula7 := rfl
theorem formula8_fold : (C (A 6) x598) = formula8 := rfl
theorem formula65_fold : (C (A 6) x594) = formula65 := rfl
theorem formula202_fold : (C (A 6) x565) = formula202 := rfl
theorem formula10_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x600))))) Pill.comp.hbc3df32630ef)) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 8) (C (C (A 7) x601) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef)) = formula11 := rfl
theorem formula166_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula166 := rfl
theorem formula12_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x603 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula12 := rfl
theorem formula161_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) = formula161 := rfl
theorem formula165_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula165 := rfl
theorem formula13_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x603 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula13 := rfl
theorem formula164_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula164 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x603 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula14 := rfl
theorem formula163_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula163 := rfl
theorem formula15_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x603 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula15 := rfl
theorem formula162_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula162 := rfl
theorem formula16_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x603 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula16 := rfl
theorem formula160_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula160 := rfl
theorem formula17_fold : (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula17 := rfl
theorem formula18_fold : (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef)) = formula18 := rfl
theorem formula19_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x606)))))))))) = formula19 := rfl
theorem formula20_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x608))) (C (A 0) (A 0))))) = formula20 := rfl
theorem formula21_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) x611)))) = formula21 := rfl
theorem formula22_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x615)))) = formula22 := rfl
theorem formula23_fold : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x615))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula23 := rfl
theorem formula24_fold : (C (A 6) (C Pill.comp.hf4c56290a723 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6))))) = formula24 := rfl
theorem formula25_fold : (C (A 7) x622) = formula25 := rfl
theorem formula26_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c)) = formula26 := rfl
theorem formula27_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23926) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 232)) (C (A 0) (A 236)))) (C (A 0) (A 2)))))))))) (C (A 7) x624))))) = formula27 := rfl
theorem formula28_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x625))))))))))) = formula28 := rfl
theorem formula29_fold : Pill.comp.must.battery = formula29 := rfl
theorem formula30_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x627)) = formula30 := rfl
theorem formula31_fold : Pill.comp.split_need.battery = formula31 := rfl
theorem formula32_fold : (C (A 6) x637) = formula32 := rfl
theorem formula33_fold : (C (A 7) x638) = formula33 := rfl
theorem formula34_fold : (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x639)) = formula34 := rfl
theorem formula35_fold : (C (A 8) Pill.comp.hf77c447d36ed) = formula35 := rfl
theorem formula159_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula159 := rfl
theorem formula36_fold : (C (A 6) x101) = formula36 := rfl
theorem formula37_fold : Pill.comp.split_sure.battery = formula37 := rfl
theorem formula38_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x643)) = formula38 := rfl
theorem formula39_fold : Pill.comp.set_tag.battery = formula39 := rfl
theorem formula40_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 89558) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x644) (C (C (A 0) (A 56)) (C (A 0) (A 5))))))))))) = formula40 := rfl
theorem formula41_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x656))))) = formula41 := rfl
theorem formula42_fold : (C (A 8) Pill.comp.hb5bbac196261) = formula42 := rfl
theorem formula43_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x657))) = formula43 := rfl
theorem formula44_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) x664))))) = formula44 := rfl
theorem formula45_fold : Pill.comp.from_sure.battery = formula45 := rfl
theorem formula46_fold : (C (A 8) x665) = formula46 := rfl
theorem formula47_fold : Pill.comp.from.battery = formula47 := rfl
theorem formula48_fold : (C (A 6) (C Pill.comp.hf4c56290a723 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0)))))) = formula48 := rfl
theorem formula49_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x667))))))) = formula49 := rfl
theorem formula50_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x679))))))) = formula50 := rfl
theorem formula51_fold : (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x680 (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula51 := rfl
theorem formula52_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x681 x689)))))) = formula52 := rfl
theorem formula53_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x126)) = formula53 := rfl
theorem formula54_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula54 := rfl
theorem formula55_fold : (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x690)))) = formula55 := rfl
theorem formula56_fold : (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2)))))))) = formula56 := rfl
theorem formula57_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x693))) = formula57 := rfl
theorem formula58_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x694))))) = formula58 := rfl
theorem formula59_fold : (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) x695)) (C (A 0) (A 2))))))))) (C (A 0) (A 30)))) = formula59 := rfl
theorem formula60_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x71)))) = formula60 := rfl
theorem formula62_fold : (C (A 6) (C Pill.nh79b839f36a69 x705)) = formula62 := rfl
theorem formula158_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x702))))))) = formula158 := rfl
theorem formula63_fold : (C (A 6) x707) = formula63 := rfl
theorem formula64_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C Pill.nhd37299fa5a7d (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) x134)))))) = formula64 := rfl
theorem formula66_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x709) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula66 := rfl
theorem formula67_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x710) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula67 := rfl
theorem formula68_fold : Pill.safe_nomm.battery = formula68 := rfl
theorem formula69_fold : Pill.safe_fol_fol.battery = formula69 := rfl
theorem formula70_fold : (C (A 8) (C (C (A 0) (A 103)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x711) (C (A 7) x718))))))) = formula70 := rfl
theorem formula71_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x720)))) = formula71 := rfl
theorem formula227_fold : (C (A 8) (C x719 (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula227 := rfl
theorem formula72_fold : (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) = formula72 := rfl
theorem formula73_fold : (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30)))) = formula73 := rfl
theorem formula74_fold : Pill.comp.h339ea2e68ca4 = formula74 := rfl
theorem formula75_fold : (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) x724))) = formula75 := rfl
theorem formula76_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 31742)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C x725 x727)))))))) = formula76 := rfl
theorem formula77_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x731)) = formula77 := rfl
theorem formula78_fold : (C (A 6) x740) = formula78 := rfl
theorem formula156_fold : (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x739)))) = formula156 := rfl
theorem formula79_fold : (C (A 8) (C (C (A 9) (C (A 5460) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 1016)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2)))))))) = formula79 := rfl
theorem formula80_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x742))))) = formula80 := rfl
theorem formula155_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x742))) = formula155 := rfl
theorem formula81_fold : (C (A 6) x746) = formula81 := rfl
theorem formula82_fold : (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h3ea44bae6ade) (C (A 6) x130)))) = formula82 := rfl
theorem formula84_fold : (C (A 6) x756) = formula84 := rfl
theorem formula90_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 1016)))) (C (A 0) (A 2)))))))) x779)) = formula90 := rfl
theorem formula94_fold : Pill.comp.split.battery = formula94 := rfl
theorem formula105_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x778))))))))) = formula105 := rfl
theorem formula106_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 228))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 6) x748)))) = formula106 := rfl
theorem formula119_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x749) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x750)))))))))) = formula119 := rfl
theorem formula123_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.h27ccd79f7b9c))) = formula123 := rfl
theorem formula125_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 11199) (C (A 0) (A 127)))) Pill.comp.h718d5d81c994)) x769)) (C (A 0) (A 0))))) = formula125 := rfl
theorem formula143_fold : (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) (C (C (A 1) (A 120)) (C (A 8) (C (C (A 9) (C (A 22388) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b))))) (C (A 6) x753))))))) = formula143 := rfl
theorem formula146_fold : (C (A 8) (C (C (A 10) (C (C (A 2) (C (A 1) (C (C (A 1701736302) (A 0)) (A 0)))) (C (A 0) (A 50)))) (C (A 8) x771))) = formula146 := rfl
theorem formula150_fold : (C (A 6) (C (C (A 3) (C (A 0) (A 222))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 Pill.comp.hbe68cd0948e4)))) (C (A 0) (A 0))))) = formula150 := rfl
theorem formula83_fold : (C (A 8) (C (C (A 1) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x126)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h3ea44bae6ade) (C (A 6) x130)))))) (C (A 9) (C (A 5) (C (A 0) (A 1)))))) = formula83 := rfl
theorem formula85_fold : (C (A 6) (C (C (A 6) x781) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x782)))))))))) = formula85 := rfl
theorem formula86_fold : (C (A 6) x785) = formula86 := rfl
theorem formula87_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x785)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula87 := rfl
theorem formula88_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x788) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x789) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh9321e1aa89c0))))))))))))) = formula88 := rfl
theorem formula232_fold : (C (A 6) x787) = formula232 := rfl
theorem formula89_fold : (C (A 8) x791) = formula89 := rfl
theorem formula91_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 127)))) Pill.comp.hee3f3036228f)) x794)) = formula91 := rfl
theorem formula92_fold : (C (A 6) x799) = formula92 := rfl
theorem formula93_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x801))) = formula93 := rfl
theorem formula185_fold : (C (A 8) x804) = formula185 := rfl
theorem formula186_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x803))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula186 := rfl
theorem formula95_fold : (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.ha96cc1666cc0))))) = formula95 := rfl
theorem formula96_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x806) (C (A 8) Pill.comp.h7f0bba18e59c)))) = formula96 := rfl
theorem formula97_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x807))))) = formula97 := rfl
theorem formula98_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 0) (A 0)) Pill.comp.h7824c2afe038))) = formula98 := rfl
theorem formula99_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x808) (C (A 0) (A 2)))))))) Pill.comp.h07c05d379bd2)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x809))))) = formula99 := rfl
theorem formula100_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x810)))))) = formula100 := rfl
theorem formula101_fold : (C (A 6) x811) = formula101 := rfl
theorem formula102_fold : (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (A 0) (A 254)) (C (A 0) (A 6))) (C (A 0) (A 16382))) (C (A 6) x816)))) = formula102 := rfl
theorem formula103_fold : (C (A 6) x817) = formula103 := rfl
theorem formula104_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x774))) = formula104 := rfl
theorem formula187_fold : (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x803))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula187 := rfl
theorem formula107_fold : (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x819)))))) = formula107 := rfl
theorem formula108_fold : (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef)) = formula108 := rfl
theorem formula153_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula153 := rfl
theorem formula109_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x821))))))))) = formula109 := rfl
theorem formula110_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x831))))) = formula110 := rfl
theorem formula111_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x831)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula111 := rfl
theorem formula112_fold : (C (A 7) (C (C (A 8) x834) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1)))))) = formula112 := rfl
theorem formula113_fold : x833 = formula113 := rfl
theorem formula124_fold : (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x844))) = formula124 := rfl
theorem formula114_fold : x833 = formula114 := rfl
theorem formula122_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x853) (C (A 0) (A 0))))))))) = formula122 := rfl
theorem formula115_fold : x833 = formula115 := rfl
theorem formula145_fold : (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x859))) = formula145 := rfl
theorem formula116_fold : x833 = formula116 := rfl
theorem formula117_fold : (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x865))) (C (A 0) (A 0))))))))) = formula117 := rfl
theorem formula118_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x867))))))) = formula118 := rfl
theorem formula120_fold : (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 8) x869) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 244)))) (C (C (A 6) (C Pill.comp.ha5658211f050 x870)) (C (A 11) x874)))))))) = formula120 := rfl
theorem formula121_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x850))))) = formula121 := rfl
theorem formula126_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x875) (C (A 8) x877)))))) = formula126 := rfl
theorem formula127_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x878)) = formula127 := rfl
theorem formula128_fold : (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x879))))) = formula128 := rfl
theorem formula129_fold : (C (A 6) x882) = formula129 := rfl
theorem formula130_fold : Pill.comp.copy_tag.battery = formula130 := rfl
theorem formula131_fold : (C (A 6) x883) = formula131 := rfl
theorem formula132_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x900))) (C (A 0) (A 0))))) = formula132 := rfl
theorem formula134_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x884) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x885))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x892)))))))) = formula134 := rfl
theorem formula133_fold : (C (A 6) x907) = formula133 := rfl
theorem formula135_fold : (C (A 6) x909) = formula135 := rfl
theorem formula136_fold : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) (C (A 6) x909)) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula136 := rfl
theorem formula137_fold : (C (A 6) x918) = formula137 := rfl
theorem formula242_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)) = formula242 := rfl
theorem formula243_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x910))) = formula243 := rfl
theorem formula244_fold : (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2)))))))) = formula244 := rfl
theorem formula245_fold : (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)) = formula245 := rfl
theorem formula138_fold : (C (A 8) (C (C (A 9) (C (A 5492) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C x919 (C (A 0) (A 2)))))))) = formula138 := rfl
theorem formula139_fold : (C (A 8) x921) = formula139 := rfl
theorem formula140_fold : (C (A 6) x923) = formula140 := rfl
theorem formula141_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x924)))))))))) = formula141 := rfl
theorem formula142_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x925))))))) = formula142 := rfl
theorem formula144_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x932)))) = formula144 := rfl
theorem formula147_fold : (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula147 := rfl
theorem formula148_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x934)))))) = formula148 := rfl
theorem formula149_fold : (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x936)))))) = formula149 := rfl
theorem formula193_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula193 := rfl
theorem formula248_fold : (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x943)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula248 := rfl
theorem formula316_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) = formula316 := rfl
theorem formula250_fold : (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef)) = formula250 := rfl
theorem formula335_fold : (C (A 8) (C (C (A 1) (C (A 6) x288)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula335 := rfl
theorem formula305_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula305 := rfl
theorem formula308_fold : (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula308 := rfl
theorem formula366_fold : (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) = formula366 := rfl
theorem formula370_fold : (C (A 8) x18) = formula370 := rfl
theorem formula319_fold : (C (A 6) x945) = formula319 := rfl
theorem formula320_fold : (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef (C (A 6) (C Pill.nh3c8e7557d37d (C (C (A 6) (C Pill.nhbbcaca505966 x786)) (C (A 0) (A 0))))))))) = formula320 := rfl
theorem formula321_fold : (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) = formula321 := rfl
theorem formula374_fold : (C (A 6) x288) = formula374 := rfl
theorem formula13_canon : formula13 = formula12 := rfl
theorem formula14_canon : formula14 = formula12 := rfl
theorem formula15_canon : formula15 = formula12 := rfl
theorem formula16_canon : formula16 = formula12 := rfl
theorem formula9_fold_nested : (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) formula202) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula9 := rfl
theorem formula23_fold_nested : (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula22) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula23 := rfl
theorem formula80_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula155)) = formula80 := rfl
theorem formula83_fold_nested : (C (A 8) (C (C (A 1) (C formula53 formula82)) (C (A 9) (C (A 5) (C (A 0) (A 1)))))) = formula83 := rfl
theorem formula87_fold_nested : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) formula86) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) = formula87 := rfl
theorem formula111_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula110) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula111 := rfl
theorem formula136_fold_nested : (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) formula135) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) = formula136 := rfl
theorem formula335_fold_nested : (C (A 8) (C (C (A 1) formula374) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) = formula335 := rfl

end Gen.RunTrap
end Link
end Formalization
