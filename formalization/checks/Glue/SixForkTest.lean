import checks.Glue.BakeDirSix

/-!
# The candidate `SixHead` field EXECUTED: the `%6` test in the class at entry-free goals (track BF3, 2026-12-09)

`Comp.SixForkRest` (`Ska/SixForkRunLay.lean`) needs, at the `%6` head forking at the parked goal, the run of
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
    let val := fun x => match minkF libT (A 0) fuel [] x (folOf w) with | some (Tone.zero _) => true | _ => false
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

end Formalization.SkaModel.SccLoop.BakeDirCheck.SixTest
