import lemmas.Ska.SccLoopShapeCheck
import checks.Ska.SccLoopShapeMutualData
import checks.Ska.SccLoopShapeMutSoftData
import checks.Ska.SccLoopShapeOrderData
import checks.Ska.SccLoopShapeFinishData
import checks.Ska.SccLoopShapeZeroData
import checks.Ska.SccLoopShapeSoftData
import checks.Ska.SccLoopShapeCallData
import checks.Ska.SccLoopShapeRegSmallData
import checks.Ska.SccLoopShapeSweepData

/-! # The sweeps of the registered sets against the model (track X13)

`SccLoopShapeCheck.lean` compares the sweeps' compile (`+run-shape` in the `%may` / `%must` compiles of
`member`) with the model on the 109 sweep compiles of `sccloop.py`'s 18 formulas, and
`SccLoopShapeRingCheck.lean` on the 5 of `ring6`; no registered set had its sweeps dumped.  The data here
are the sweeps of the committed hint runs of the registered sets (`tools/hoon/sweepaudit.py`: the run of
`sccreal.py OUT --hint --one --reg SET` with `--shape-lib`; its hint dump is byte for byte the set's
committed one, so these sweeps are those of the committed `%done` records), every set of a `laze` in the
order of `+rep:in` (`--rep`).

THE ENVIRONMENT.  `ShapeCheck.runOk` / `colOk` read `pure` (the `cod` of the call environment, which
`+run-shape` reads at a direct call, at `+mean-konst` and in `+hinted`) from the views of the members and
the outside callees only.  The Hoon reads `pure:(~(got by code.long-ska) b)`: on the registered sets a
`%mean` whose trap's bell is in no view (`dec` inlined into a member: its `~_` trap is a constant) makes the
model's run `none` at that environment.  `envS` reads `pure` from the case's code table, as `envR` of
`SccLoopHintRegCheck.lean` does for the `%done` pass; `runOkE` / `colOkE` are `runOk` / `colOk` at a
call environment given as a parameter (at `envOf` they are those, checked on their 109 compiles below). -/

namespace Formalization.SkaModel.SccLoop.ShapeRegCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck (norm nounOfStr envOf Ent)
open Formalization.SkaModel.SccLoop.ShapeData (ShapeRec)
open Formalization.SkaModel.SccLoop.ShapeCheck (decode shapeXOf lazeN prodOk runOk colOk)
open Formalization.Compiler (TSet)

/-- `[bell pure]` of the code table of a case (`[bell nomm pure]`, `pure` `0` is yes). -/
def pureOf (cds : List (String × List String)) (cs : String) : List (Noun × Bool) :=
  (((cds.find? (·.1 == cs)).map (·.2)).getD []).filterMap fun s =>
    match nounOfStr s with
    | Noun.cell k (Noun.cell _ p) => some (k, p == A 0)
    | _ => none

/-- The call environment of a sweep compile: `envOf` of the views, `pure` from the case's code table. -/
def envS (cds : List (String × List String)) (cs : String) (mem out : List Ent) : CallEnv :=
  let e := envOf mem out
  { e with cod := fun b => match (pureOf cds cs).find? (·.1 == b.toNoun) with
      | some x => some x.2
      | none => e.cod b }

/-- A call environment of a compile from its case and its views. -/
abbrev EnvF := List (String × List String) → String → List Ent → List Ent → CallEnv

/-- `ShapeCheck.runOk` at the call environment `ev`: the dumped `laze` (sets through `nrm`), `id-gen`
and `sofs`. -/
def runOkE (ev : EnvF) (S : Type) [HoonSet S] (nrm : List Nat → List Nat) (cds : List (String × List String))
    (r : ShapeRec) : Bool :=
  match decode r with
  | none => false
  | some d =>
    match runShape (S := S) (shapeEnvOf (shapeXOf cds r.cs d.mem d.out) (ev cds r.cs d.mem d.out)) Option.none
        d.nm GoalS.done rsSt0 with
    | none => false
    | some (l, st) => lazeN nrm l == nounOfStr r.l && st.idg == r.idg && norm (HoonSet.toList st.sofs) == r.sofs

/-- `ShapeCheck.colOk` at the call environment `ev`: `lazeRealG` gives `(collapsed, sur)`, and `shape`. -/
def colOkE (ev : EnvF) (S : Type) [HoonSet S] (cds : List (String × List String)) (r : ShapeRec) : Bool :=
  match decode r with
  | none => false
  | some d =>
    lazeRealG (S := S) (shapeXOf cds r.cs d.mem d.out) d.mode (ev cds r.cs d.mem d.out) ⟨d.nm, d.cape, d.data, 64⟩
        == some (d.col, d.sur) &&
      bakeNeedOrd d.col (Sock.mk d.cape d.data) == d.shape

/-- The views' environment of `SccLoopShapeCheck.lean`. -/
def envV : EnvF := fun _ _ mem out => envOf mem out

/-! At `envV` (that is `envOf`), `runOkE` and `colOkE` are `runOk` and `colOk` by their text; on the 109
compiles of `sccloop.py` they hold at both environments. -/
#guard ShapeData.recs.all fun r => runOkE envV TSet norm ShapeData.codes r && colOkE envV TSet ShapeData.codes r
#guard ShapeData.recs.all fun r => runOkE envS TSet norm ShapeData.codes r && colOkE envS TSet ShapeData.codes r

/-- Every record of a dump: decoded, the run (`laze` in the compiler's order of every set, `id-gen`,
`sofs`), `(collapsed, sur)` and `shape`, at `envS`; the product (`prodOk`). -/
def allOk (recs : List ShapeRec) (codes : List (String × List String)) : Bool :=
  recs.all fun r => (decode r).isSome && runOkE envS TSet id codes r && colOkE envS TSet codes r && prodOk r

/-- Pins of a dump: records, `%must` records, records with a soft call in `sofs`, records of a member of
an SCC of several bells, records with `keep`, and records where the views' environment gives `none`. -/
def pins (recs : List ShapeRec) (codes : List (String × List String)) : List Nat :=
  [recs.length, (recs.filter (·.must)).length, (recs.filter (·.sofs != [])).length,
   (recs.filter (·.mem.length > 1)).length, (recs.filter (·.keep)).length,
   (recs.filter fun r => !runOk TSet id codes r).length]

/-! The pins: 2,070 sweep compiles of the eight sets of tonight (and 299 of `sweep`), every one green; 306 of members of an SCC of
several bells (`mutual`, `mutsoft`, `call`); 623 with a soft call in `sofs`; `keep` is set at NONE (no
`%must` compile that is not `free` in these sets, so `prodOk`'s `keep` branch (`was` for `+meet-sure`) is
not exercised); the views' environment gives `none` at 458 (the `pure` of a bell in no view). -/

/-! ## `mutual` (track X11): a core of two arms `ev`, `od` calling each other -/
#guard allOk ShapeMutualData.recs ShapeMutualData.codes
#guard pins ShapeMutualData.recs ShapeMutualData.codes = [110, 69, 14, 65, 0, 65]

/-! ## `mutsoft` (track X12): a soft call between members of a multi-bell SCC -/
#guard allOk ShapeMutSoftData.recs ShapeMutSoftData.codes
#guard pins ShapeMutSoftData.recs ShapeMutSoftData.codes = [204, 128, 54, 129, 0, 129]

/-! ## `order` (track X10): two soft entries that allocate -/
#guard allOk ShapeOrderData.recs ShapeOrderData.codes
#guard pins ShapeOrderData.recs ShapeOrderData.codes = [30, 20, 12, 0, 0, 0]

/-! ## `finish` (track X12): three allocating soft entries -/
#guard allOk ShapeFinishData.recs ShapeFinishData.codes
#guard pins ShapeFinishData.recs ShapeFinishData.codes = [72, 50, 36, 0, 0, 0]

/-! ## `zero` (track X12): the zero cells of `softaudit.py` beside the soft loop of u7 -/
#guard allOk ShapeZeroData.recs ShapeZeroData.codes
#guard pins ShapeZeroData.recs ShapeZeroData.codes = [318, 212, 113, 0, 0, 21]

/-! ## `soft` (track X9): the soft class, K43's cases -/
#guard allOk ShapeSoftData.recs ShapeSoftData.codes
#guard pins ShapeSoftData.recs ShapeSoftData.codes = [291, 194, 90, 0, 0, 72]

/-! ## `call` (track X11): the three forms of `%2` at a non-empty soft map, scry, kept hints -/
#guard allOk ShapeCallData.recs ShapeCallData.codes
#guard pins ShapeCallData.recs ShapeCallData.codes = [607, 402, 239, 112, 0, 27]

/-! ## `regsmall` (track X7): hoon.hoon's gates `dec` .. `sum`, the made cores `u1` .. `u6` -/
#guard allOk ShapeRegSmallData.recs ShapeRegSmallData.codes
#guard pins ShapeRegSmallData.recs ShapeRegSmallData.codes = [438, 292, 65, 0, 0, 144]

/-! ## `sweep` (track X13 aim 3): the ten zero cells of `sweepaudit.py`, each after a soft call in a sweep -/
#guard allOk ShapeSweepData.recs ShapeSweepData.codes
#guard pins ShapeSweepData.recs ShapeSweepData.codes = [299, 194, 68, 80, 0, 116]
/-- The record of the first occurrence of each zero cell at a non-empty soft set (`sweepaudit.txt`, the
committed tally of the audited run: the dump holds no goal and no soft set at a node): its case, `%must`,
the number of soft calls in its `sofs`, its number of members.  In order: `%mean` constant trap `%done`,
`%11` other cell `%next`, `%6` `+laze-branch`, `%6` `+laze-leaps`, atom key first compiled `%next`, outside
callee compiled `%done`, first compiled `%pick` / `%done`, atom key first compiled `%done`, first
compiled `%next` (the last four in the `%may` sweep of a two-bell SCC). -/
def zeroAt : List Nat := [4, 7, 13, 16, 19, 25, 34, 45, 56, 67]
#guard zeroAt.map (fun i => (ShapeSweepData.recs.drop i).head?.map fun r => (r.cs, r.must, r.sofs.length, r.mem.length)) =
  [some ("sw1", true, 1, 1), some ("sw2", true, 1, 1), some ("sw3", true, 1, 1), some ("sw4", true, 2, 1),
   some ("sw5", true, 1, 1), some ("sw6", true, 1, 1), some ("sw7", false, 1, 2), some ("sw8", false, 1, 2),
   some ("sw9", false, 1, 2), some ("sw10", false, 1, 2)]

end Formalization.SkaModel.SccLoop.ShapeRegCheck
