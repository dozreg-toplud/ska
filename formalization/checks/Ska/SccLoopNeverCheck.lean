import checks.Sweep
import checks.Ska.SccLoopShapeRegCheck
import checks.Ska.SccLoopHintCallCheck
import checks.Ska.SccLoopShapeNeverData
import checks.Ska.SccLoopHintNeverData
import checks.Ska.SccLoopShapeHotData
import checks.Ska.SccLoopHintHotData
import checks.Ska.SccLoopShapeMeanData

/-! # The cells no record met, a hot jet callee, and the set `mean` in the sweeps (track X14, TEST ONLY)

The audits of `+run` (`softaudit.py`, track X12) and of `+run-shape` (`sweepaudit.py`, track X13) left cells that
NO record of the registered sets meets, at either soft set.  From the Hoon (`desk/lib/nock-compilation.hoon`):

* a `%mean` whose CONSTANT trap's argument is soft cannot be reached: the need of a constant trap is `[%none ~]`
  (4603, `+run` 4348) and `+sound-far` is `&` at it (7777), so no soft entry is made (4608, `+run` 4368);
* an `%11` whose atom tag is not `hint-static` (4578, `+run` 4303: only its body is compiled): set `never`,
  `ha1` (under `%done`), `ha2` (under `%next`);
* a `%mean` whose COMPUTED trap is sound (`~_  p` is `|.(p)`, the clue the cons `[[1 bat] [0 1]]`): `mt1`
  (`~_(+ ..)`: the trap reads its context whole), `mt2` (`~_(!! ..)`: it reads nothing);
* a `%6` taken by `+kerf` because its goal is BIG (`+laze-big` 4538, `+lazy-big` 4208): both passes cap a `%6`'s
  own product at `lazy-max` (4547, 4277), so the goal is made of fork trees read side by side after it: `kb3`,
  `kb4`;
* a HOT JET callee (a ring with a driver in `jets-hot`; every registered set ran at `jets-hot` `~`): set `hot`,
  run with `sccreal.py --hot` (a `[%jets ..]` poke after the boot, a driver for the ring of `dec`), `hj1` (a call
  of `dec` after the soft call), `hj2` (in the soft call's argument).  `+callee-need` answers the driver's need
  without a compile (4635), so the callee has no `nary.cache` entry: `--hot` puts it FIRST in the lists of the
  outside callees of the prints, with that need and its ring, and the call environments read it there (the
  model's `jet` from `+run-shape`'s own test, the `%done` pass's `sure` as `[%none ~]`, line 3998).

Each cell is compiled after the soft call of the loop of u7 (`_zq`): at an empty soft set in the `%may` sweep and
at a non-empty one in the `%must` sweeps and the `%done` pass.  WHERE each cell occurs is the committed tally
`tools/hoon/neveraudit.txt` (`sweepaudit.py --sum` of the audited runs; the dumps hold no goal and no soft set
at a node).  The records are checked here by the committed functions, imported, not copied: the sweeps by
`allOk` (`runShape` at `envS`, `lazeRealG`, the product by `prodOkE (keptSur meetSure)`), the `%done` pass by
`oneConjG` and `finOkG` at `envR` with the dump's rings.

The set `mean` (track X9) had no sweep data: its key sweep (the closure of `mug`) is too large for
`sccreal.py --hint-dump`.  `sccreal.py --no-keys` runs the cases only (the key sweep comes after the last case,
so the cases' records are the same; the hint dump of the run is `regmeanhintdump.txt` byte for byte). -/

namespace Formalization.SkaModel.SccLoop.NeverCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.ShapeRegCheck (allOk pins)
open Formalization.SkaModel.SccLoop.ShapeData (ShapeRec)
open Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.SccLoop.HintRegCheck (tabOf sndOf ringsOf envR finOkG oneConjG ringFlagOk)

/-- The `%done` guards of a hint dump: the rings agree with the jet flags, and at every record every conjunct
of `oneConj` holds and `finishLFCS2` gives the compiler's straight. -/
def doneOk (regs : List RegRec) (codes : List String) : Bool :=
  let tab := tabOf codes
  regs.all fun g => ringFlagOk g && oneConjG (envR tab (some (ringsOf g))) (sndOf tab) g.d ==
    [true, true, true, true, true, true, true, true] && finOkG (envR tab (some (ringsOf g))) (sndOf tab) g.d == 0

/-- The sweep records whose outside callees hold a callee that `+run-shape` takes as a hot jet. -/
def hotRecs (recs : List ShapeRec) : List Nat :=
  (recs.zipIdx.filter fun (r, _) => match ShapeCheck.decode r with
    | some d => d.out.any (·.jet)
    | none => false).map (·.2)

/-- The first record of each cell at a NON-EMPTY soft set (`neveraudit.txt`, the tally of the audited run: the
dump holds no goal and no soft set at a node): its case, `%must`, a soft call in `sofs`.  `never`: `%11` atom tag
not `hint-static` under `%done` and `%next`, `%mean` computed trap sound, `%6` kerf big; `hot`: a hot jet callee
under `%done` and `%next`.  Each is the first `%must` sweep of its case. -/
def firstAt (recs : List ShapeRec) (is : List Nat) : List (Option (String × Bool × Bool)) :=
  is.map fun i => (recs.drop i).head?.map fun r => (r.cs, r.must, r.sofs != [])

/-! ## `never`: 96 sweep compiles, 66 `%done` compiles, every one green -/
#guard allOk ShapeNeverData.recs ShapeNeverData.codes
#guard pins ShapeNeverData.recs ShapeNeverData.codes = [96, 64, 36, 0, 0, 0]
#guard firstAt ShapeNeverData.recs [1, 7, 13, 25] =
  [some ("ha1", true, true), some ("ha2", true, true), some ("mt1", true, true), some ("kb3", true, true)]
#guard HintNeverData.regs.length = 66
-- (all 66, 36 s: `doneOk HintNeverData.regs HintNeverData.codes`, in `tools/sweeps/SccLoopNeverCheck.lean`, track
-- T5, 2026-12-07, last run: true; here every 4th record)
#guard doneOk (Sweep.stride 4 HintNeverData.regs) HintNeverData.codes

/-! ## `hot`: 24 sweep compiles (18 with the hot callee among the outside callees), 14 `%done` compiles, green -/
#guard allOk ShapeHotData.recs ShapeHotData.codes
#guard pins ShapeHotData.recs ShapeHotData.codes = [24, 16, 12, 0, 0, 0]
#guard hotRecs ShapeHotData.recs = [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23]
#guard firstAt ShapeHotData.recs [1, 4] = [some ("hj1", true, true), some ("hj2", true, true)]
#guard HintHotData.regs.length = 14
#guard doneOk HintHotData.regs HintHotData.codes

/-! ## `mean`: 75 sweep compiles, green; at the views' environment the model's run is `none` at 18 (a trap's
bell in no view, as on the other sets) -/
-- (all 75, 518 s: `allOk ShapeMeanData.recs ShapeMeanData.codes`, in `tools/sweeps/SccLoopNeverCheck.lean`, track
-- T5, 2026-12-07, last run: true, record by record: the records from 33 on take 1 to 33 s each; here every 4th
-- of the first 33, each under a second)
#guard allOk (Sweep.stride 4 (ShapeMeanData.recs.take 33)) ShapeMeanData.codes
#guard pins ShapeMeanData.recs ShapeMeanData.codes = [75, 50, 23, 0, 0, 18]

end Formalization.SkaModel.SccLoop.NeverCheck
