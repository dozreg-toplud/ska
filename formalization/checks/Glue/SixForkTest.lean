import checks.Glue.BakeDirSix

/-!
# The candidate `SixHead` field EXECUTED: the `%6` test in the class at entry-free goals (track BF3, 2026-12-09)

`Comp.SixForkRest` (`Ska/SixForkRunTail.lean` since track BF4) needs, at the `%6` head forking at the parked goal, the run of
the test `c` at `%next [this rc]` (`rc` the test's register, the jump the `%brn` block after `+lazy-shut`):
its frame (`FrameG`, for `TailKeep`) and its semantics (`rc` holds the test's value at the `%brn` block).
`SixHead` (`Glue/DirFrag.lean`, B29's) asks the test only at `%pick` (`DoneGS … true`), which does not give
it (BF2's report, section 3).  The candidate field (BF2 7.2): `NextGC0 lib N env P fc c`, the test in the
class at entry-free goals.  Here it is run at every `%6` head of the B harness that `SixHead` admits:

* **B26's 2,064 sites** (`six2064`, each a top cons `[[6 c a b] q]`): their 3 distinct tests (`tests2064`),
  the frame of `NextGC0` (`frame0`) at the 24 entry-free goals of `goals0` at `cxEnv` and `cxEnvT6`, and the
  semantics (`semT`): `c` alone and `[7 c R]` (B26's 9 readers, `c` at `R`'s result, an entry-free goal)
  under `%done` at `cxEnvT6`, against `+mink` on B26's 8 subjects.  The narrower class at goals
  `ofSure [this r]` only is the 4 of the 24 goals whose sure is `lazyReg 0`.
* **At the fork runs themselves** (`testAtFork`): inside each head's own run at the parked goal where it
  forks (B28's `forkFrame` sites), the steps of `sixNextForkC` up to the test (`+re`, `+fork`, `+id`, the
  branches, `+sect`, `+past-fork`, the `%brn` block, `+lazy-shut`), then `frame0` of the test at the goal
  and state it gets there, `[ofSure [this rc]]` with `jmp0` of the `%brn` block.
* **BP1's 944 parked sites** (a cons's head parked behind a hinted tail, `BakeDirPast`, its `siteK` 1132
  and 1133, admitted since B29 dropped `c.pure`): BP1's guard shows that every test of its row is the
  harness's call `cxY = [2 [0 3] [1 [1 0]]]`; here `cxY` at the 24 goals at `cxEnv` and `cxEnvT6`, and its
  semantics at BP1's three callees (`[1 0]`, `[1 1]`, `[0 1]`, `semCall`).

No run fails (the counts at each guard), so adding the field excludes no head the class covers.

* **The branches at the kids' goals** (`kidRuns`, for `Comp.tailKeep_of`): `NextG7`'s tag premise
  `TagOK (rid :: region)` FAILS at the kids' entries at every fork run (they carry the parked block's tag,
  `copyTag`), so SixHead's `Ha` / `Hb` do not apply at the kids as stated; the branches' `TagCS (rid :: region)`
  fails at 1,032 of the 5,160 runs per branch (the branch is the call: its `+kern` proxies the kid's block
  with the outer tag, and `+sect` threads that key); their frames hold at all.
* **`TailKeep` itself** (`tailKeepB`, SixForkRest's clause): holds at all 5,160 fork runs per env.
-/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck.SixTest
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.BakeRun Formalization.SkaModel.SccLoop.BakeDirCheck Lazy

/-- The test of a site `[[6 c a b] q]`. -/
def testOf : Nomm → Option Nomm
  | Nomm.cons (Nomm.n6 c _ _) _ => some c
  | _ => none

/-- Distinct by their formula. -/
def dedupF (l : List Nomm) : List Nomm :=
  l.foldl (fun acc x => if acc.any (fun y => folOf y == folOf x) then acc else acc ++ [x]) []

/-- The distinct tests of the 2,064 sites. -/
def tests2064 : List Nomm := dedupF (six2064.filterMap testOf)

/-- The frame of `NextGC0` at the 24 goals at one env, tallied. -/
def frames (env : CallEnv) (cs : List Nomm) : List Nat :=
  tl10 (cs.flatMap fun c => goals0.map fun (L, th, g) => frame0 env c L th g)

/-- The 4 goals of `goals0` at `ofSure [this r]` (the narrower class). -/
def goalsThis : List (Lazy LS × Jmp × Comp.Gen FM) :=
  goals0.filter fun (L, _, _) => L.sure.ned == Need.this 0 && L.bond.isEmpty && L.fork.isEmpty

/-- The semantics of a test at one env: `c` alone and `[7 c R]` for B26's readers under `%done`, per
subject the run's code (`runOne`: 0 agrees with `+mink`) and whether `+mink` gives a value. -/
def semT (env : CallEnv) (c : Nomm) : List (Nat × Bool) :=
  (c :: readers.map fun r => Nomm.n7 c r).flatMap fun w =>
    let val := fun x => match minkF libRow (A 0) fuel [] x (folOf w) with | some (Tone.zero _) => true | _ => false
    match finishLFC (S := LS) (Map := FM) env w NeedOrd.this Cape.no (fun n => (n, [])) with
    | some st => subs6.map fun x => (runOne env.need (folOf w) st x, val x)
    | none => [(7, false)]

/-- Tallied: the codes, and the runs with a value. -/
def semTally (l : List (Nat × Bool)) : List Nat × Nat := (tl10 (l.map (·.1)), (l.filter (·.2)).length)

/-! ## At the fork runs: the test's goal and state inside `sixNextForkC` -/

/-- `sixNextForkC`'s steps before the test (`Comp.sixNextForkC_apart`): `+re`, `+fork`, `+id`, the no
branch, the yes branch, `+sect`, `+past-fork`, the `%brn` block, `+lazy-shut`; the test's register and the
`%brn` block's label. -/
def preTest (env : CallEnv) (c a b : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat) :
    CM FM (Nat × Nat) := do
  let rCond ← re
  let (x0, x1) ← forkL ⟨laz, th⟩ rCond
  let rid ← idM
  let rb := rid :: region
  let condBefore ← getCond
  let nex1 ← runLC env Option.none b (CGoalL.next x1.laz x1.th) rb
  let condBetween ← getCond
  let nex0 ← runLC env Option.none a (CGoalL.next x0.laz x0.th) rb
  let (lazy, yes, nuh) ← sect nex0 nex1 x0.th.there x1.th.there rb condBefore condBetween
  let lazy ← liftO (pastFork env.cod lazy c)
  let o ← emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩
  let _ ← lazyShut o lazy
  pure (rCond, o)

/-- The test's frame at a fork run of a site (`frame0` at `[ofSure [this rc]]`, `jmp0` of the `%brn` block,
the state after `+lazy-shut`): its code, 10 when not a fork run, 11 no run or not a site. -/
def testAtFork (env : CallEnv) (nm : Nomm) (L : Lazy LS) (th : Jmp) (g0 : Comp.Gen FM) : Nat :=
  match nm with
  | Nomm.cons (Nomm.n6 c a b) q =>
    match (do
        let (hed, tel, o) ← splitL (S := LS) (Map := FM) ⟨L, th⟩
        let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q []
        let nex2 ← runLC env Option.none q (CGoalL.next tel nexh.th) []
        let nex2 ← pastL env.cod nex2 (Nomm.n6 c a b) []
        pure (nexh, nex2) : CM FM (NextL LS × NextL LS)) g0 with
    | none => 11
    | some ((nexh, nex2), g2) =>
      if sixPath nexh.laz a b != 2 then 10 else
      match preTest env c a b nexh.laz nex2.th [] g2 with
      | none => 11
      | some ((rc, o), gK) => frame0 env c (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o) gK
  | _ => 11

/-- Counts of the values 0 .. 11. -/
def tl12 (l : List Nat) : List Nat := (List.range 12).map fun c => (l.filter (· == c)).length

/-! ## The branches at the kids' goals

At a fork run the branches run at the kids' goals `[[~ lok] ~ [k ofSure [n lok]]]` in the region `rid :: region`
(`rid` the fork's id), from the states after `+id` and after the no branch.  `+fork` gives the kids the tag of
the parked block (`copyTag`), which has `region` as a suffix, not `rid :: region`: so `NextG7`'s premise
`TagOK (rid :: region)` at the kid's entry does not hold, and SixHead's `Ha` / `Hb` do not apply there as
stated.  What the tail needs of the branches (`Comp.tailKeep_of`) is run here: the kid entry's tag, the
branch's `TagCS (rid :: region)` (new tags and new `cond` keys' tags in the branches' region), and its frame. -/

/-- `t` has `R` as a suffix (`Comp.Sfx`, decided). -/
def sfxB (R t : List Nat) : Bool := decide (R.length ≤ t.length) && t.drop (t.length - R.length) == R

/-- `TagOK R` at every entry of `laz`: 0 holds, 1 not. -/
def tagOKB (R : List Nat) (g : Comp.Gen FM) (laz : Lazy LS) : Nat :=
  if (entries laz).all fun e => match (HoonMap.get g.tags e.1 : Option (List Nat)) with
    | some t => sfxB R t | none => true then 0 else 1

/-- `TagCS R g g'` (decided): 0 holds, 1 a new tag off `R`, 2 a new `cond` key's tag off `R`, 3 `drop`. -/
def tagCSB (R : List Nat) (g g' : Comp.Gen FM) : Nat :=
  if !((List.range (g'.bo + 2)).all fun k => match (HoonMap.get g'.tags k : Option (List Nat)) with
    | some t => (HoonMap.get g.tags k : Option (List Nat)) == some t || sfxB R t | none => true) then 1 else
  if !((List.range (g'.re + 2)).all fun k => match (HoonMap.get g'.cond k : Option (Nat × List Nat)) with
    | some (_, t) => (match (HoonMap.get g.cond k : Option (Nat × List Nat)) with
        | some (_, t') => t' == t | none => false) || sfxB R t
    | none => true) then 2 else
  if g'.drop != g.drop then 3 else 0

/-- A run's frame at a goal with entries (`frame0`, the result's entries at the goal's labels or new):
0 holds, 2 `re`/`bo`/`drop`, 3 an old block's `par`/`fin` changed, 4 a new block out of range or jumping past
`bo`, 5 the jump at an entry, 6 the jump neither the goal's nor new, 7 a result entry neither the goal's nor
new. -/
def kidFrame (L : Lazy LS) (th : Jmp) (g0 g1 : Comp.Gen FM) (nex : NextL LS) : Nat :=
  let blk := fun (g : Comp.Gen FM) (k : Nat) => (HoonMap.get g.blocks k : Option Blob)
  let glabs := (entries L).map Prod.fst
  let labs := (entries nex.laz).map Prod.fst
  if !(decide (g0.re ≤ g1.re) && decide (g0.bo ≤ g1.bo) && g1.drop == g0.drop) then 2 else
  if !((List.range g0.bo).all fun k => match blk g0 k with
    | some b => (match blk g1 k with | some b' => b'.par == b.par && b'.fin == b.fin | none => false)
    | none => true) then 3 else
  if !((List.range (g1.bo + 2)).all fun k => match blk g1 k with
    | some b' => (match blk g0 k with
        | some b => b'.par == b.par && b'.fin == b.fin
        | none => decide (g0.bo ≤ k) && decide (k < g1.bo)) && (finJumps b'.fin).all fun j => decide (j.there < g1.bo)
    | none => true) then 4 else
  if labs.contains nex.th.there then 5 else
  if !(nex.th == th || decide (g0.bo ≤ nex.th.there)) then 6 else
  if !(labs.all fun o => glabs.contains o || (decide (g0.bo ≤ o) && decide (o < g1.bo))) then 7 else 0

def getG : CM FM (Comp.Gen FM) := fun g => some (g, g)

/-- At a fork run of a site: the no kid's and the yes kid's `TagOK (rid :: region)` (`tagOKB`), their
`TagOK region` (`region = []` here: always), the branches' `TagCS (rid :: region)` (`tagCSB`) and frames
(`kidFrame`); `[10]` when not a fork run, `[11]` no run or not a site. -/
def kidRuns (env : CallEnv) (nm : Nomm) (L : Lazy LS) (th : Jmp) (g0 : Comp.Gen FM) : List Nat :=
  match nm with
  | Nomm.cons (Nomm.n6 c a b) q =>
    match (do
        let (hed, tel, o) ← splitL (S := LS) (Map := FM) ⟨L, th⟩
        let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q []
        let nex2 ← runLC env Option.none q (CGoalL.next tel nexh.th) []
        let nex2 ← pastL env.cod nex2 (Nomm.n6 c a b) []
        pure (nexh, nex2) : CM FM (NextL LS × NextL LS)) g0 with
    | none => [11]
    | some ((nexh, nex2), g2) =>
      if sixPath nexh.laz a b != 2 then [10] else
      match (do
          let rCond ← re
          let (x0, x1) ← forkL ⟨nexh.laz, nex2.th⟩ rCond
          let rid ← idM
          let gI ← getG
          let nex1 ← runLC env Option.none b (CGoalL.next x1.laz x1.th) [rid]
          let gR ← getG
          let nex0 ← runLC env Option.none a (CGoalL.next x0.laz x0.th) [rid]
          pure (rid, x0, x1, gI, nex1, gR, nex0) : CM FM _) g2 with
      | none => [11]
      | some ((rid, x0, x1, gI, nex1, gR, nex0), gQ) =>
        [tagOKB [rid] gI x1.laz, tagOKB [rid] gR x0.laz, tagCSB [rid] gI gR, tagCSB [rid] gR gQ,
         kidFrame x1.laz x1.th gI gR nex1, kidFrame x0.laz x0.th gR gQ nex0]
  | _ => [11]

/-- `Comp.TailKeep gF g1 nex.laz (ForkLabs o g.bo)` at a fork run of a site (decided): from the state after
`+fork` (`gF`) to the head's final state, the blocks at `o`, `bo + 5`, `bo + 6`, `bo + 7` kept, `bo` up,
`cond` changed only at keys allocated in between (`CondFresh`), no result entry at those labels.  0 holds,
1 a block changed, 2 `bo`, 3 `cond`, 4 an entry, 10 not a fork run, 11 no run, not a site or not parked. -/
def tailKeepB (env : CallEnv) (nm : Nomm) (L : Lazy LS) (th : Jmp) (g0 : Comp.Gen FM) : Nat :=
  match nm with
  | Nomm.cons (Nomm.n6 c a b) q =>
    match (do
        let (hed, tel, o) ← splitL (S := LS) (Map := FM) ⟨L, th⟩
        let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q []
        let nex2 ← runLC env Option.none q (CGoalL.next tel nexh.th) []
        let nex2 ← pastL env.cod nex2 (Nomm.n6 c a b) []
        pure (nexh, nex2) : CM FM (NextL LS × NextL LS)) g0 with
    | none => 11
    | some ((nexh, nex2), g2) =>
      if sixPath nexh.laz a b != 2 then 10 else
      match nexh.laz with
      | Lazy.mk _ [] [(o, _)] =>
        match (do let rc ← re; forkL (S := LS) (Map := FM) ⟨nexh.laz, nex2.th⟩ rc) g2,
          runLC (S := LS) (Map := FM) env Option.none (Nomm.n6 c a b) (CGoalL.next nexh.laz nex2.th) [] g2 with
        | some (_, gF), some (nex, g1) =>
          let labs := [o, g2.bo + 5, g2.bo + 6, g2.bo + 7]
          if !(labs.all fun k => (HoonMap.get g1.blocks k : Option Blob) == HoonMap.get gF.blocks k) then 1 else
          if !(decide (gF.bo ≤ g1.bo)) then 2 else
          if !(decide (gF.re ≤ g1.re) && (List.range (g1.re + 2)).all fun k =>
              (HoonMap.get g1.cond k : Option (Nat × List Nat)) == HoonMap.get gF.cond k ||
                (decide (gF.re ≤ k) && decide (k < g1.re))) then 3 else
          if ((entries nex.laz).map Prod.fst).any (labs.contains ·) then 4 else 0
        | _, _ => 11
      | _ => 11
  | _ => 11

/-! ## BP1's calling test -/

/-- BP1's callees: `[1 0]` (the harness's), `[1 1]`, `[0 1]`. -/
def callees : List Noun := [cxFol, C (A 1) (A 1), C (A 0) (A 1)]
def bellOf (k : Noun) : Bell := ⟨Sock.mk Cape.no (A 0), k⟩
/-- `cxEnvT6` at the callee `k` (BP1's `envOf`). -/
def envOf (k : Noun) : CallEnv :=
  { cxEnvT6 with need := fun b => if b = bellOf k then some NeedOrd.this else none
                 cod := fun b => if b = bellOf k then some false else none }
/-- The harness's call `cxY` at the callee `k`. -/
def callY (k : Noun) : Nomm := Nomm.n2 (Nomm.n0 3) (Nomm.n1 k) (some (bellOf k, Option.none))

-- B26's 2,064 sites hold 3 distinct tests, all pure: `[0 2]`, `[0 3]`, `[1 k]`
#guard (six2064.length, (six2064.filterMap testOf).length, tests2064.length, tests2064.all (·.pure)) =
  (2064, 2064, 3, true)
-- the class at entry-free goals: the frame of `NextGC0` holds at all 72 runs at each env (the 12 at
-- `ofSure [this r]` among them)
#guard (frames cxEnv tests2064, frames cxEnvT6 tests2064,
    tl10 (tests2064.flatMap fun c => goalsThis.map fun (L, th, g) => frame0 cxEnv c L th g), goalsThis.length) =
  ([72, 0, 0, 0, 0, 0, 0, 0, 0, 0], [72, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12, 0, 0, 0, 0, 0, 0, 0, 0, 0], 4)
-- the semantics: all 240 runs (3 tests, 10 compiles, 8 subjects) agree with `+mink`; 69 give a value
#guard semTally (tests2064.flatMap (semT cxEnvT6)) = ([240, 0, 0, 0, 0, 0, 0, 0, 0, 0], 69)

-- at the fork runs: all 2,064 sites at the 24 goals (49,536 runs at each env): the head forks at 5,160, and
-- the test's frame holds at its goal there at every one, at `cxEnv` and at `cxEnvT6`; 44,376 do not fork
#guard (tl12 (six2064.flatMap fun nm => goals0.map fun (L, th, g) => testAtFork cxEnv nm L th g),
    tl12 (six2064.flatMap fun nm => goals0.map fun (L, th, g) => testAtFork cxEnvT6 nm L th g)) =
  ([5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44376, 0], [5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44376, 0])

-- BP1's calling test at the 24 goals at `cxEnv` and `cxEnvT6`: the frame holds at every run; its
-- semantics at the three callees: all 240 runs agree with `+mink`, 54 give a value
#guard (frames cxEnv [cxY], frames cxEnvT6 [cxY]) =
  ([24, 0, 0, 0, 0, 0, 0, 0, 0, 0], [24, 0, 0, 0, 0, 0, 0, 0, 0, 0])
#guard semTally (callees.flatMap fun k => semT (envOf k) (callY k)) = ([240, 0, 0, 0, 0, 0, 0, 0, 0, 0], 54)

-- the branches at the kids' goals, at all 5,160 fork runs per env: `NextG7`'s tag premise
-- `TagOK (rid :: region)` fails at both kids' entries at every one (`copyTag`: the parked block's tag); the
-- branches' `TagCS (rid :: region)` fails at 1,032 runs each (a `cond` key off it: the branch is the call,
-- whose `+kern` proxies the kid's block with that tag; `+sect` then threads it), and holds at 4,128;
-- the branches' frames hold at all of them
#guard (let rs := six2064.flatMap fun nm => goals0.map fun (L, th, g) => kidRuns cxEnv nm L th g
  let fk := rs.filter (·.length == 6)
  (fk.length, (List.range 6).map fun i => tl12 (fk.map fun r => r.getD i 99), rs.length - fk.length)) =
  (5160, [[0, 5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4128, 0, 1032, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4128, 0, 1032, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], 44376)

-- `TailKeep` at `ForkLabs` (SixForkRest's clause) holds at all 5,160 fork runs at `cxEnv` and at `cxEnvT6`
#guard (tl12 (six2064.flatMap fun nm => goals0.map fun (L, th, g) => tailKeepB cxEnv nm L th g),
    tl12 (six2064.flatMap fun nm => goals0.map fun (L, th, g) => tailKeepB cxEnvT6 nm L th g)) =
  ([5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44376, 0], [5160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44376, 0])

end Formalization.SkaModel.SccLoop.BakeDirCheck.SixTest
