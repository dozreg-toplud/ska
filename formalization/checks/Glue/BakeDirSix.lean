import checks.Glue.BakeDirDone
import lemmas.Ska.CompSixLSCheck
import checks.Sweep

/-!
# `ParkSix`'s contract EXECUTED on the harness (track B26, 2026-12-09)

`Glue.ParkSix` (`Glue/DirFrag.lean`) was `ParkHalf` at `SixHead` until B26: a cons or `%10` whose hinted part `q`
is in the class at entry-free goals and parks the half of a `%6` head is in the class at entry-free goals
(`NextGC0`).  Track B27: that is now the theorem `Glue.parkHalfSix`, and `ParkSix` is its runs whose
parked head leaps or forks (`¬ KerfStep`, `¬ SimpleStep`): the leap and fork counts below.
B25 tested only that the 2,064 harness nomms it takes in are in `HalfAnn` with it; here its conclusion is
run on them.  Every one of the 2,064 (B22's harness, `BakeDirDone` section `Track B25`) is
itself the site: a top cons `[[6 c a b] q]` with `q` hinted.

* The frame of `NextGC0` (`frame0`): at the 24 entry-free goals `ofSure` of `LSXCheck.sures` (six sure
  needs, from `bunt` to `[[r ~] r']`), two jumps, two states (`SixCheck.statesH`), at `cxEnv` and at
  `cxEnvT` (the callee's need `this`): the run returns, `re`/`bo` up and `drop` kept, every old block keeps
  `par` and `fin` (`GrowR`), every new block is in `[g0.bo, g1.bo)` and jumps below `g1.bo`, the jump at no
  entry and the goal's or new, the result's entries new.  All 2 x 49,536 runs.
* The first step of the parked head at its parked goal (`parkedPath`: `+split`, then `+past` of `q`, then
  `sixPath`): `+leap` 4,128, `+kerf` 23,736, `+fork` 5,160 (the goal's head half a pair: the parked block
  re-pointed), phase S 16,512 (the half asks nothing).  So the contract is run through all four steps.
* The semantics (`sem7`): the code of `[7 S R]` under `%done` at `cxEnvT` (where `CalleeNec` holds; at
  `cxEnv` the callee `[1 0]` breaks it, `BakeDirCheck` section `DirFrag's callee`) for 9 readers `R`
  (`[0 1]` .. `[0 6]` and three pairs: `S` runs at `R`'s result, an entry-free goal; its parked step
  leaps 1,806, `+kerf`s 7,482, forks 5,160, phase S 4,128 of the 18,576 compiles), on 8 subjects: all
  148,608 runs agree with `+mink` (28,336 give a value, 120,272 crash on both sides); of the value runs
  3,024 at a compile whose parked head leaps, 15,132 `+kerf`s, 2,592 forks, 7,588 phase S.

No run fails, so `SixHead` needs no narrowing.  The numbers above are the full run (`contract six2064`,
about 75 s, in `tools/sweeps/BakeDirSix.lean`); the guard here runs every 4th nomm (about 20 s).
-/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.BakeRun

/-- `cxEnv` with the callee's need `this` (`BakeDirHot.cxEnvT`). -/
def cxEnvT6 : CallEnv := { cxEnv with need := fun b => if b = cxBell then some NeedOrd.this else none }

/-- The 2,064 harness nomms `NextAnn.six` takes in. -/
def six2064 : List Nomm := outH.filter fun nm => halfAnnJ cxEnv nm

/-- `ParkSix`'s site at the top: a cons parking a `sixHeadB` head behind a hinted `q` of `nextAnnJ`. -/
def sixSite (nm : Nomm) : Bool := match nm with
  | Nomm.cons p q => hinted cxEnv.cod q == some true && sixHeadB cxEnv p && nextAnnJ cxEnv q
  | _ => false

/-- A tally over the codes 0 to 9. -/
def tl10 (l : List Nat) : List Nat := (List.range 10).map fun c => (l.filter (· == c)).length

/-- The entry-free goals: `ofSure` of the six sures, two jumps, two states. -/
def goals0 : List (Lazy LS × Jmp × Comp.Gen FM) :=
  LSXCheck.sures.flatMap fun s => LSXCheck.jumps.flatMap fun th => SixCheck.statesH.map fun g => (Lazy.ofSure s, th, g)

/-- `NextGC0`'s frame at one run: 0 holds, 1 no run, 2 `re`/`bo`/`drop`, 3 an old block changed, 4 a new
block out of range or jumping past `bo`, 5 the jump at an entry, 6 the jump neither the goal's nor new,
7 a result entry not new. -/
def frame0 (env : CallEnv) (nm : Nomm) (L : Lazy LS) (th : Jmp) (g0 : Comp.Gen FM) : Nat :=
  match runLC (S := LS) (Map := FM) env Option.none nm (CGoalL.next L th) [] g0 with
  | none => 1
  | some (nex, g1) =>
    let blk := fun (g : Comp.Gen FM) (k : Nat) => (HoonMap.get g.blocks k : Option Blob)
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
    if !(labs.all fun o => decide (g0.bo ≤ o) && decide (o < g1.bo)) then 7 else 0

/-- The first step of the parked `%6` head at its parked goal (`sixPath`: 0 leap, 1 kerf, 2 fork,
3 phase S; 7 not a parked cons, 8 no run). -/
def parkedPath (env : CallEnv) (nm : Nomm) (L : Lazy LS) (th : Jmp) (g0 : Comp.Gen FM) : Nat :=
  match nm with
  | Nomm.cons (Nomm.n6 _ a b) q =>
    match (do
        let (hed, _, o) ← splitL (S := LS) (Map := FM) ⟨L, th⟩
        pastL env.cod ⟨hed, jmp0 o⟩ q [] : CM FM (NextL LS)) g0 with
    | some (nexh, _) => sixPath nexh.laz a b
    | none => 8
  | _ => 7

/-- The readers `R` of `[7 S R]`: `S` runs at `R`'s result, an entry-free goal. -/
def readers : List Nomm :=
  [Nomm.n0 1, Nomm.n0 2, Nomm.n0 3, Nomm.n0 4, Nomm.n0 5, Nomm.n0 6,
   Nomm.cons (Nomm.n0 4) (Nomm.n0 3), Nomm.cons (Nomm.n0 5) (Nomm.n0 2), Nomm.cons (Nomm.n0 3) (Nomm.n0 2)]

def subs6 : List Noun :=
  [A 3, C (A 0) (A 1), C (A 1) (A 0), C (A 0) (C (A 1) (A 2)), C (C (A 0) (A 1)) (A 1),
   C (A 1) (C (A 0) (A 0)), C (C (A 1) (A 0)) (C (A 0) (A 1)), C (C (C (A 0) (A 1)) (A 0)) (C (A 1) (A 0))]

/-- Per reader: the parked step of `S` in `[7 S R]` under `%done` at `cxEnvT6`, and per subject the run's
code (`runOne`: 0 agrees with `+mink`) and whether `+mink` gives a value. -/
def sem7 (nm : Nomm) : List (Nat × List (Nat × Bool)) :=
  readers.map fun r =>
    let w := Nomm.n7 nm r
    let path := match runLC (S := LS) (Map := FM) cxEnvT6 Option.none r (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM) with
      | some (nex, g) => parkedPath cxEnvT6 nm nex.laz nex.th g
      | none => 9
    let val := fun s => match minkF libT (A 0) fuel [] s (folOf w) with | some (Tone.zero _) => true | _ => false
    match finishLFC (S := LS) (Map := FM) cxEnvT6 w NeedOrd.this Cape.no (fun n => (n, [])) with
    | some s => (path, subs6.map fun x => (runOne cxEnvT6.need (folOf w) s x, val x))
    | none => (path, [(7, false)])

/-- The contract at a list of nomms, in one pass: the frame codes at `cxEnv` and at `cxEnvT6` over the
24 goals, the parked head's first step there, the parked steps of the `[7 S R]` compiles, the codes of
their runs, the runs with a value, and those at a compile whose parked head forks. -/
def contract (nms : List Nomm) :
    List Nat × List Nat × List Nat × List Nat × List Nat × Nat × Nat :=
  let sems := nms.flatMap sem7
  let runs := (sems.map (·.2)).flatten
  (tl10 (nms.flatMap fun nm => goals0.map fun (L, th, g) => frame0 cxEnv nm L th g),
   tl10 (nms.flatMap fun nm => goals0.map fun (L, th, g) => frame0 cxEnvT6 nm L th g),
   tl10 (nms.flatMap fun nm => goals0.map fun (L, th, g) => parkedPath cxEnv nm L th g),
   tl10 (sems.map (·.1)), tl10 (runs.map (·.1)), (runs.filter (·.2)).length,
   ((sems.filter (·.1 == 2)).flatMap (·.2) |>.filter (·.2)).length)

-- every one of the 2,064 is the site itself
#guard (six2064.length, (six2064.filter sixSite).length) = (2064, 2064)
-- the contract on every 4th of the 2,064 (the full run, 2,064 nomms, about 75 s: `tools/sweeps/BakeDirSix.lean`):
-- the frame holds at all 12,384 runs at each env; the parked head leaps, `+kerf`s, forks, phase S; the
-- 4,644 compiles of `[7 S R]` by that step; all 37,152 runs agree with `+mink`, 7,068 with a value, 668
-- of those at a forking compile
#guard contract (Formalization.Sweep.stride 4 six2064) =
  ([12384, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12384, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1040, 5924, 1292, 4128, 0, 0, 0, 0, 0, 0],
   [455, 1865, 1292, 1032, 0, 0, 0, 0, 0, 0], [37152, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7068, 668)

/-! ## The `%7` row (B25's `restK` 0, 672 nomms): `p` a `%6` head at `q`'s results

B25 7.2 asked whether `[7 p q]` with `p` a `sixHeadB` head can be restricted to `q`'s `this`-only results
(where the head never forks).  TESTED: no.  Under `%done` none of the 672 `q`'s results is `this`-only;
480 have an entry, where the head leaps 60, `+kerf`s 120 (`Comp.nextG7_sixKerf`) and FORKS 300; the
other 192 results are entry-free (phase S).  At the 24 entry-free goals of `goals0`: leap 1,344, `+kerf`
2,688, fork 6,720 (all at results with entries, none `this`-only), phase S 5,376 (entry-free).  So the row
needs the head's fork at a goal with entries, as `ParkSix` does (the new tower's `%7` reads a re-pointed
entry of `q`'s result through `FrontRG`, `Ska/CompGenSeven.lean`). -/

/-- B25's `%7` row. -/
def row7 : List Nomm := outJ.filter fun nm => cat nm != 0 && restK nm == 0

/-- `p`'s first step at `q`'s result (`sixPath`), plus 10 when that result is not `this`-only, plus 20
when it has no entry. -/
def step7 (nm : Nomm) (goal : CGoalL LS) (g0 : Comp.Gen FM) : Nat :=
  match nm with
  | Nomm.n7 (Nomm.n6 _ a b) q =>
    match runLC (S := LS) (Map := FM) cxEnv Option.none q goal [] g0 with
    | some (nex, _) => sixPath nex.laz a b + (if thisOnly nex.laz then 0 else 10) +
        (if (entries nex.laz).isEmpty then 20 else 0)
    | none => 99
  | _ => 98

/-- The nonzero counts of the codes below 100. -/
def tlPairs (l : List Nat) : List (Nat × Nat) :=
  ((List.range 100).map fun c => (c, (l.filter (· == c)).length)).filter (·.2 != 0)

#guard (row7.length, tlPairs (row7.map fun nm => step7 nm CGoalL.done gen0)) =
  (672, [(10, 60), (11, 120), (12, 300), (33, 192)])
#guard tlPairs (row7.flatMap fun nm => goals0.map fun (L, th, g) => step7 nm (CGoalL.next L th) g) =
  [(10, 1344), (11, 2688), (12, 6720), (33, 5376)]

end Formalization.SkaModel.SccLoop.BakeDirCheck
