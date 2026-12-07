import checks.Ska.TotInvGenCheck
import checks.Ska.RawInvRegGated
import checks.Ska.HotUnaryData

/-! # `+compile-unary` with `jets-hot` NOT `~`, EXECUTED (track T3, 2026-12-07, TEST ONLY)

`Glue.HotKeeps` (`Glue/DireMap.lean`) asks `OptTotal` of what `+compile-unary` gives where `jets-hot`
is not `~`.  No pair the statement reaches is such (`Glue.hotKeeps_of_reach`: `PokeReach` admits no
`%jets` poke), but the real compiler runs them after a `%jets` poke: `tools/hoon/hotunary.hoon`, on the
registered corpus (`regport.py --set all`), pokes `[%jets ..]` right after the boot (mode 0: the ring of
`dec`'s `$`, as X14's `sccreal.py --hot`; mode 1: every ring `call.cole` holds after the boot; the need
of every driver the sample whole), then every case as `[%full ..]` and `[%dire b &]` at every key the
boot did not have; every `+compile-unary` after the boot runs at `jets-hot` not `~`.  The data
(`HotUnaryData.lean`, `tools/hoon/hotunary.py`, MANIFEST row `hotunarydata`) are the RAW straights of
`mono.cache` and `nary.cache` at the end (bells and noun payloads as mugs; `%imm` of the mug of `0` /
`1` put back, `RawInvRegGated.unmug`).

Per straight: the seven clauses of `Opt.TotInv` (`TotInvGenCheck.totB`: `[acyclic, parNodup, passOK,
downPar, defFirst, noLti, defOnceR]`) and the twin of `ReadsLoop` (`RawInvRegFold.keptInfo`, the pick
`headD`, as `DireMapCheck.factsB`).

RESULT: NOTHING FAILS.  The runs (tallies in the header of `HotUnaryData.lean`): 1,356 `[%dire b &]`
per mode, no crash; 1,356 (mode 0) and 1,354 (mode 1) whole-subject straights made at `jets-hot` not
`~`, 42 and 585 of them with a ring op through a hot ring, every one of these 627 different from the
compile at `jets-hot = ~` and equal to the cold compile at the state's `jets-hot`; `+optimize` returns
on all 5,428 straights of the caches.  Here the 946 distinct straights with a hot ring op of at most
10,000 characters (338 longer ones are not in the data): all eight facts hold on each. -/

namespace Formalization.SkaModel.Raw.HotUnaryCheck

open Formalization.SkaModel

/-- A straight of the data with its flags (`hotunary.hoon`'s record `%flag`). -/
structure Row where
  idx : Nat
  mode : Nat
  mono : Bool
  nargs : Nat
  ok : Bool
  nhot : Nat
  nring : Nat
  same : Nat
  sameh : Nat
  blks : List (Nat × Blob)

def rows : List Row :=
  HotUnaryData.cases.zipIdx.map fun (c, i) =>
    ⟨i, c.1, c.2.1 == 1, c.2.2.1, c.2.2.2.1 == 1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1,
      c.2.2.2.2.2.2.2.1, OptRingCheck.blocksOf c.2.2.2.2.2.2.2.2⟩

/-- The seven clauses and the twin of `ReadsLoop`, on the blocks with the immediates put back. -/
def factsB (r : Row) : List Bool :=
  let l := RawInvRegGated.unmug r.blks
  let k := RawInvRegFold.keptInfo (fun l => l.headD 0) r.nargs l
  TotInvGenCheck.totB l ++ [k.1 && k.2.1]

/-- Per class: the straights, the blocks in all, and per fact the indices failing (on the facts
`fs`, computed once). -/
def tally (fs : List (Row × List Bool)) (p : Row → Bool) : Nat × Nat × List (List Nat) :=
  let xs := fs.filter fun x => p x.1
  (xs.length, (xs.map fun x => x.1.blks.length).sum,
    (List.range 8).map fun i => (xs.filter fun x => x.2.getD i true == false).map (·.1.idx))

/-- The classes: all, whole-subject, n-ary, per mode. -/
def classes : List (String × (Row → Bool)) :=
  [("all", fun _ => true), ("mono", (·.mono)), ("nary", fun r => !r.mono),
    ("mode0", fun r => r.mode == 0), ("mode1", fun r => r.mode == 1)]

def none8 : List (List Nat) := List.replicate 8 []

/-! ## The guards -/

-- 946 straights (362 whole-subject, 584 n-ary); every whole-subject one differs from the cold compile
-- at `jets-hot = ~` and equals the cold compile at the state's `jets-hot` (`same` 0, `sameh` 1; not
-- asked at the n-ary ones, 3); the pill's `+optimize` returns on all
#guard (rows.length, (rows.filter (·.mono)).length,
  rows.all (fun r => if r.mono then r.same == 0 && r.sameh == 1 else r.same == 3 && r.sameh == 3),
  rows.all (·.ok)) == (946, 362, true, true)

-- THE FACTS: `[acyclic, parNodup, passOK, downPar, defFirst, noLti, defOnceR]` and the twin of
-- `ReadsLoop` hold on every straight (39,197 blocks), per kind and per mode: nothing fails (about 30 s)
#guard (let fs := rows.map fun r => (r, factsB r)
  classes.map fun (n, p) => (n, tally fs p)) ==
  [("all", 946, 39197, none8), ("mono", 362, 17952, none8), ("nary", 584, 21245, none8),
    ("mode0", 55, 2608, none8), ("mode1", 891, 36589, none8)]

end Formalization.SkaModel.Raw.HotUnaryCheck
