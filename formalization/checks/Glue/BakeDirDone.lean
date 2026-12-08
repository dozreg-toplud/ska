import checks.Glue.BakeDirCheck

/-! # `DirFragDone` beyond the 84 members, EXECUTED (track B21, 2026-12-09, about 25 s)

`DirFragDone` (`Glue/DirFrag.lean`) is asked of every annotated nomm of `DirFrag` outside `HalfAnn`.
Beyond the 84 members, on the 501 `%done` compiles of real code (`BakeDirCheck.dones3`, each at its
env): 164 are in `DirFrag` (`dfc` code 0), 160 of them in `HalfAnn` (`halfAnnB`; 154 in `TailAnn`).
The 4 others are four records of ONE nomm, `[6 [5 [1 k] [0 28]] [1 k'] [p q]]` with `q` a hinted
`TailAnn` chain that calls at its tail (`[7 [10 [28 [0 57]] [0 1]] CALL]`) and `p` pure, `shapeOK`, NOT
of `consShape` (`[7 [[0 29] [0 1]] [7 [10 [6 [0 120]] [0 2]] [7 [0 1] [4 [0 6]]]]]`: a `%10` of
`consShape` parts and a `%4`), so `p`'s half is parked behind `q` and `NextAnn`'s parked heads (`pOK`,
`consShape`) miss it.  At the 4 the run fact's testable parts hold: the run under `%done` returns with
the jump and the labels apart (2 entries), and the compiler's `%done` finish (`finishLFCS2`, `pes = ~`)
agrees with `+mink` on 10 subjects each (40 runs; 694 over the 164, none bad).  With `NextAnn`'s parked
head widened to any pure `shapeOK` nomm (`halfAnnW`, which a proof would take with that head in
`NextG7` at the parked goal: `TenShapeG7` widened from `tenShape` to `Frag0`), all 164 and the 84
members are in it. -/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.SccLoop.SoftAgreeCheck
open Formalization.SkaModel.BakeRun Formalization.SkaModel.SccLoop.BakeTabCheck
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.SkaModel.SccLoop.BakeDoneCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- Per `%done` record in `DirFrag`: `halfAnnB`, `tailAnnB`, the shape flags (only at the tail, a
call in a `%6` test, a `%10`, `%6`-free), the run row, the contract runs at `pes = ~`. -/
def rowB21 (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Bool × (Bool × Bool × Bool × Bool) × (Bool × Bool × Nat) × List Nat) :=
  (decode r).bind fun d =>
    let e := env r d
    if codeU (dfc e d.nm) != 0 then none else
    let k := Sock.mk d.cape d.data
    let runs : List Nat :=
      match runLCS2 (S := LS) (Map := TreapMap mugF) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
      | Option.none => [99]
      | some (nex, g1) =>
        match (shapeColT nex.laz d.cape).bind fun ord => (needOrdAllocRegs ord g1.g).map fun x => (ord, x) with
        | Option.none => [98]
        | some (ord, _, _) =>
          match finishLFCS2 (S := LS) (Map := TreapMap mugF) e snd TreapMap.tap d.nm ord d.cape
              (fun n => bakeNeed n k) Option.none with
          | some s => runAll e.need (folOf d.nm) d.cape d.data s
          | Option.none => [97]
    some (halfAnnB e d.nm, tailAnnB d.nm, (tailOnly d.nm, callInTest d.nm, hasTen d.nm, sixCount d.nm == 0),
      labRow e d.nm, runs)

def rowsB21 := HintRegCheck.regs.filterMap (fun g => rowB21 (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
  HintSoftCheck.regs.filterMap (fun g => rowB21 (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
  HintSoftCheck.regsM.filterMap (fun g => rowB21 (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
  HintSoftCheck.regsO.filterMap (fun g => rowB21 (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)

def shp : Nomm → String
  | Nomm.cons p q => "[" ++ shp p ++ " " ++ shp q ++ "]"
  | Nomm.n7 p q => "7(" ++ shp p ++ " " ++ shp q ++ ")"
  | Nomm.n6 c a b => "6(" ++ shp c ++ " " ++ shp a ++ " " ++ shp b ++ ")"
  | Nomm.n10 a v q => "T" ++ toString a ++ "(" ++ shp v ++ " " ++ shp q ++ ")"
  | Nomm.n2 p _ (some _) => "C(" ++ shp p ++ ")"
  | Nomm.n2 p q Option.none => "2(" ++ shp p ++ " " ++ shp q ++ ")"
  | Nomm.n5 p q => "5(" ++ shp p ++ " " ++ shp q ++ ")"
  | Nomm.n3 p => "3(" ++ shp p ++ ")"
  | Nomm.n4 p => "4(" ++ shp p ++ ")"
  | Nomm.n0 a => "0." ++ toString a
  | Nomm.n1 _ => "1"
  | _ => "?"

def nextAnnW (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => nextAnnB env (Nomm.cons p q) ||
    (hinted env.cod q == some true && p.pure && shapeOK p && nextAnnB env q)
  | nm => nextAnnB env nm

def halfAnnW (env : CallEnv) : Nomm → Bool
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnW env a && halfAnnW env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnW env (Nomm.cons p q)
  | nm => halfAnnB env nm

def rowsW := HintRegCheck.regs.filterMap (fun g => (decode g.d).map fun d => (HintRegCheck.envG g g.d d, d.nm)) ++
  HintSoftCheck.regs.filterMap (fun g => (decode g.d).map fun d => (HintSoftCheck.envG g g.d d, d.nm)) ++
  HintSoftCheck.regsM.filterMap (fun g => (decode g.d).map fun d => (HintSoftCheck.envM g g.d d, d.nm)) ++
  HintSoftCheck.regsO.filterMap (fun g => (decode g.d).map fun d => (HintSoftCheck.envO g g.d d, d.nm))
def dirW := rowsW.filter fun (e, nm) => codeU (dfc e nm) == 0
def outs := rowsB21.filter (!·.1)

-- 164 `%done` compiles in `DirFrag`, 160 in `HalfAnn`, 154 in `TailAnn`
#guard (rowsB21.length, (rowsB21.filter (·.1)).length, (rowsB21.filter (·.2.1)).length) = (164, 160, 154)
-- the 4 outside: calls off the tail, none in a `%6` test, a `%10`, a `%6`; ONE nomm
#guard outs.all fun r => r.2.2.1 == (false, false, true, false)
#guard ((dirW.filter fun (e, nm) => !halfAnnB e nm).map fun (_, nm) => shp nm).eraseDups =
  ["6(5(1 0.28) 1 [7([0.29 0.1] 7(T6(0.120 0.2) 7(0.1 4(0.6)))) 7(T28(0.57 0.1) C(0.1))])"]
-- the run returns, the jump and the labels apart, 2 entries; the contract: 40 runs agree there, 694 over the 164
#guard outs.all fun r => r.2.2.2.1 == (true, true, 2)
#guard (BakeRun.tally (outs.map (·.2.2.2.2)).flatten, (outs.map (·.2.2.2.2)).flatten.all (· < 7)) =
  ([40, 0, 0, 0, 0, 0, 0], true)
#guard BakeRun.tally (rowsB21.map (·.2.2.2.2)).flatten = [694, 0, 0, 0, 0, 315, 631]
-- the parked head widened to any pure `shapeOK` nomm: all 164, and the 84 members
#guard ((dirW.filter fun (e, nm) => halfAnnW e nm).length, (memberEnvs.filter fun (e, nm) => halfAnnW e nm).length) =
  (164, 84)

/-! ## Track B22: the parked head the tower takes next

`TenShapeG7` is proved (track B22), so a parked head of `consShape` or `tenShape` is in `NextG7` at
every goal.  The one nomm outside `HalfAnn` parks `[7 [[0 29] [0 1]] [7 [10 [6 [0 120]] [0 2]] [7 [0 1]
[4 [0 6]]]]]`: its `%7` chain runs `[4 [0 6]]` FIRST, at the parked goal (an entry), and the rest at
that run's results, which have no entry (`%4` runs its part at a fresh register).  So the widening
it needs is narrower than `Frag0` at every goal: a head of `consShape` or `tenShape`, or a `%7` over
a run with entry-free results that starts with a `%4` at the parked goal (`entFree4`); its proof
needs `%4` at a flat goal (the open `ClosedSN4`, at flat goals only) and nothing else.  Track B23:
PROVED (`Comp.nextG7_n4` at flat flag-free goals, `Glue.nextG7_headF`, `NextAnn.half` over
`Glue.headF`); the guards below run the Lean `headF`, so `DirFragDone` is asked at no real compile. -/

/-- The parked head: the Lean `Glue.headF` (track B23: PROVED in the class at flat flag-free goals,
`Glue.nextG7_headF`, and taken by `NextAnn.half`; its `entFree4` asks the `%4`'s operand and the
`%7`s' first parts without `%6`, and nothing of pure / `shapeOK`, which `NextAnn.half` asks of the
whole head; B22's test asked those per part instead). -/
def headF (nm : Nomm) : Bool := Glue.headF nm

def nextAnnF (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => nextAnnB env (Nomm.cons p q) ||
    (hinted env.cod q == some true && p.pure && shapeOK p && headF p && nextAnnB env q)
  | nm => nextAnnB env nm

def halfAnnF (env : CallEnv) : Nomm → Bool
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnF env a && halfAnnF env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnF env (Nomm.cons p q)
  | nm => halfAnnB env nm

-- the parked head of `headF`: all 164, and the 84 members
#guard ((dirW.filter fun (e, nm) => halfAnnF e nm).length, (memberEnvs.filter fun (e, nm) => halfAnnF e nm).length) =
  (164, 84)
-- the 4 records are the only `%6` over a cons in `DirFrag` whose first part's head is beyond `consShape` and `tenShape`
#guard (dirW.filter fun (e, nm) => !halfAnnF e nm || (match nm with
    | Nomm.n6 _ _ (Nomm.cons p _) => !(consShape p || Glue.tenShape p)
    | _ => false)).length = 4

/-! ## Track B22: where `DirFragDone` is asked, on a calling harness (the map of its aim 3)

`DirFragDone` is the run fact of the class outside `HalfAnn`.  On a harness of 27,028 nomms of depth
two over `[0 2]`, `[0 3]`, `[1 0]` and the direct call `cxY` (cons, `%7`, `%10`, `%6`), 15,365 are in
the class with a call (`dfc`, `shapeOK`, `shapeDeep`), and 12,714 of them are outside `halfAnnF`.  By
the first place a call sits there: in a `%6` test 4,640; in both halves of a cons 1,932; in a part of
a `%10` 1,358; in the first part of a `%7` (run at the second part's results) 1,508; elsewhere 3,276
(a cons whose half is a `%6` with a calling branch, e.g. `[[0 2] [6 [0 2] [0 2] CALL]]`).  Each is a
closure of the new tower under calls that `DirFragDone` stands for. -/

def bothCall : Nomm → Bool
  | Nomm.cons p q => (ncalls p != 0 && ncalls q != 0) || bothCall p || bothCall q
  | Nomm.n7 p q | Nomm.n5 p q | Nomm.n10 _ p q | Nomm.n2 p q _ => bothCall p || bothCall q
  | Nomm.n3 p | Nomm.n4 p => bothCall p
  | Nomm.n6 c a b => bothCall c || bothCall a || bothCall b
  | _ => false
/-- a call in the first part of a `%7` (run at the second part's results) -/
def callInSeven : Nomm → Bool
  | Nomm.n7 p q => ncalls p != 0 || callInSeven p || callInSeven q
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n10 _ p q | Nomm.n2 p q _ => callInSeven p || callInSeven q
  | Nomm.n3 p | Nomm.n4 p => callInSeven p
  | Nomm.n6 c a b => callInSeven c || callInSeven a || callInSeven b
  | _ => false
def callInTen : Nomm → Bool
  | Nomm.n10 _ v q => (ncalls v != 0 || ncalls q != 0) || callInTen v || callInTen q
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n2 p q _ => callInTen p || callInTen q
  | Nomm.n3 p | Nomm.n4 p => callInTen p
  | Nomm.n6 c a b => callInTen c || callInTen a || callInTen b
  | _ => false

def cl0 : List Nomm := [Nomm.n0 2, Nomm.n0 3, Nomm.n1 (A 0), cxY]
def cl1 : List Nomm := cl0 ++ (cl0.flatMap fun a => cl0.flatMap fun b =>
  [Nomm.cons a b, Nomm.n7 a b, Nomm.n10 6 a b] ++ (cl0.map fun c => Nomm.n6 c a b))
def cl2 : List Nomm := cl1 ++ (cl1.flatMap fun a => cl1.flatMap fun b => [Nomm.cons a b, Nomm.n7 a b])
def inCls := cl2.filter fun nm => codeU (dfc cxEnv nm) == 0 && shapeOK nm && Comp.shapeDeep nm && ncalls nm != 0
def outF := inCls.filter fun nm => !halfAnnF cxEnv nm
def cat (nm : Nomm) : Nat :=
  if callInTest nm then 0 else if bothCall nm then 1 else if callInTen nm then 2 else if callInSeven nm then 3 else 4

-- the map
#guard (cl2.length, inCls.length, outF.length, BakeRun.tally (outF.map cat)) =
  (27028, 15365, 12714, [4640, 1932, 1358, 1508, 3276, 0, 0])


/-! ## Track B23: the class beyond, the `%6` step (TEST of aim 2's first step)

`NextAnn` (B23: `half` over `headF`) has no `%6`: a `%6` with a calling branch is in `NextAnn` only
through `TailAnn` without `%6`, i.e. never.  `closed0_n6` is proved (a `%6` at an entry-free goal, its
test pure and its branches in `NextGC0`), so `NextAnn` takes the step `[6 c a b]`, `c` pure `shapeOK`, `a`
and `b` of the kind, at no new proof.  `nextAnnG` / `halfAnnG` are `nextAnnB` / `halfAnnF` with that step
and with B23's `headF` heads (in `half` at the cons and the `%10`), recursively, and `ConsPark` over a
tail with `%6` (B23: `nextGC0_consPark` never read its no-`%6` premise).  The map below counts
what it covers of B22's 12,714: 1,536 (11,178 left: a `%6` test 4,640, both halves 1,848, a `%10` part
1,358, a `%7`'s first part 794, elsewhere 2,538).  What the rest needs, by its first samples (`nstr`):
`[10 [6 [0 2]] CALL]` and `[10 [6 CALL] [0 2]]` are in `NextAnn` (`ten`, `half`) but `HalfAnn` has no
`%10` top (`doneGS_of_nextGC0` takes a cons or `[0 a]`); `[7 CALL [[0 2] CALL]]` runs a call chain at the
result of a `NextAnn` cons, which keeps its parked bond (flat, with an entry), where `n7x` asks an
entry-free one (a flat-results clause of `NextAnn` runs is missing); `[[6 [0 2] [0 2] [0 2]] [CALL CALL]]`
parks a head with `%6` (a `%6` at a flat goal with an entry: re-pointing); a call in a `%6` test
needs `+past-fork` (a hinted test).  The 2,538 left elsewhere were not sampled again. -/

def nextAnnG (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => nextAnnB env (Nomm.cons p q) ||
      (tailAnnB p && sixCount p == 0 && Glue.callsAt0 p && hinted env.cod p == some true && q.pure && shapeOK q) ||
      (hinted env.cod q == some true && p.pure && shapeOK p && headF p && nextAnnG env q) ||
      (hinted env.cod q == some true && hinted env.cod p == some true && callChainB p && nextAnnG env q)
  | Nomm.n10 a v r => nextAnnB env (Nomm.n10 a v r) ||
      (a != 0 && hinted env.cod v == some true && r.pure && shapeOK r && headF r && nextAnnG env v) ||
      (a != 0 && hinted env.cod v == some true && hinted env.cod r == some true && callChainB r &&
        nextAnnG env v) ||
      (a != 0 && hinted env.cod r == some true && v.pure && shapeOK v && sixCount v == 0 && nextAnnG env r)
  | Nomm.n7 p q => nextAnnB env (Nomm.n7 p q) || (pOK p && nextAnnG env q) || (nextAnnG env p && callChainB q)
  | Nomm.n6 c a b => c.pure && shapeOK c && nextAnnG env a && nextAnnG env b
  | nm => nextAnnB env nm

def halfAnnG (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => halfAnnB env (Nomm.n7 p q) ||
      ((pOK p || (p.pure && shapeOK p && tenShapeB p)) && halfAnnG env q) ||
      (nextAnnG env p && tailAnnB q && sixCount q == 0)
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnG env a && halfAnnG env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnG env (Nomm.cons p q)
  | nm => halfAnnB env nm

/-- A nomm as text, the direct call `cxY` as `CALL` (for the samples below). -/
def nstr : Nomm → String
  | Nomm.n0 a => s!"[0 {a}]"
  | Nomm.n1 _ => "[1 k]"
  | Nomm.cons p q => s!"[{nstr p} {nstr q}]"
  | Nomm.n2 p q i => if i.isSome then "CALL" else s!"[2 {nstr p} {nstr q}]"
  | Nomm.n3 p => s!"[3 {nstr p}]"
  | Nomm.n4 p => s!"[4 {nstr p}]"
  | Nomm.n5 p q => s!"[5 {nstr p} {nstr q}]"
  | Nomm.n6 c a b => s!"[6 {nstr c} {nstr a} {nstr b}]"
  | Nomm.n7 p q => s!"[7 {nstr p} {nstr q}]"
  | Nomm.n10 a v q => s!"[10 [{a} {nstr v}] {nstr q}]"
  | _ => "?"

def outG := inCls.filter fun nm => !halfAnnG cxEnv nm

-- the real compiles and the members stay in; of B22's 12,714 outside `halfAnnF`, how many the `%6` step takes
#guard ((dirW.filter fun (e, nm) => halfAnnG e nm).length, (memberEnvs.filter fun (e, nm) => halfAnnG e nm).length) =
  (164, 84)
#guard (outG.length, BakeRun.tally (outG.map cat)) = (11178, [4640, 1848, 1358, 794, 2538, 0, 0])

/-! ## Track B24: the `%10` top of `HalfAnn`, and `%7`s over a `q` whose results have no entry

Aim 1: `doneGS_of_nextGC0` takes a `%10` (`runLC_n10_simple`: under `%done` a `%10` runs as its run
under `%next (lazy-from-reg re)` into the block `[don re]`, as a cons does), so `HalfAnn.top` takes a
`NextAnn` cons OR `%10` (`halfAnnT`): 217 more of B22's 12,714 (the `%10` row 1,358 -> 1,141).
Aim 2: both `n7x` (`NextAnn`, `HalfAnn`) take `q` of the class itself with `SevenRes` in place of a
`TailAnn` `q`: either `TailCalls` without `%6` (`TailCalls`' `[7 p q]` takes `p` of the kind: a call in
`p` runs at `q`'s results, which have no entry; `[7 [6 [0 2] [0 2] [0 2]] [7 CALL [0 2]]]`; 280 more in
a scratch run), or `p` a calling chain over a `q` with flat results (`flatKB`, the Lean `Glue.FlatK`:
`[7 CALL [[0 2] CALL]]`; 28 more); and `NextAnn.cpark` takes a hinted head of the kind over a pure tail
(`ConsPark`'s `TailAnn` chain before; `[[[0 2] CALL] [6 [0 3] [0 2] [0 2]]]`; 2,223 more in a scratch
run).  `halfAnnH`: 2,531 more, 8,430 left.  THE MAP of what is left (aim 3; `consK` of the top: a cons
whose hinted tail parks a pure head with `%6` (0), both parts hinted (3), not a cons (5)): both halves
1,783 = 27 + 1,677 + 79; a `%10` part 714 = 189 + 525; a `%7`'s first part 294 = 108 + 186; elsewhere
999 = 837 + 162; a `%6` test 4,640 (`+past-fork`).  Outside the `%6` tests ALL of it asks the class
at a FLAT goal WITH an entry: a pure `%6` as the parked head (`[[6 [0 2] [0 2] [0 2]] [[0 3] CALL]]`,
1,161), a calling head of the kind behind a hinted tail (`[[6 [0 3] [0 2] CALL] [[0 3] CALL]]`, 1,677),
and `[7 p q]` with `p` of the kind at `q`'s flat results (`[7 [10 [6 [0 2]] CALL] [CALL [1 k]]]`, 952):
`NextAnn` in `NextG7` at flat flag-free goals, not only `NextGC0`. -/

/-- `TailCalls` (track B24: `[7 p q]` with both parts of the kind). -/
def tailCallsW (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => tailCallsW env p && tailCallsW env q
  | Nomm.n2 p (Nomm.n1 _) (some (bl, Option.none)) => p.pure && !env.pure bl
  | nm => nm.pure

/-- `halfAnnG` with the `%10` top (aim 1 alone). -/
def halfAnnT (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => halfAnnB env (Nomm.n7 p q) ||
      ((pOK p || (p.pure && shapeOK p && tenShapeB p)) && halfAnnT env q) ||
      (nextAnnG env p && tailAnnB q && sixCount q == 0)
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnT env a && halfAnnT env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnG env (Nomm.cons p q)
  | Nomm.n10 a v r => halfAnnB env (Nomm.n10 a v r) || nextAnnG env (Nomm.n10 a v r)
  | nm => halfAnnB env nm

/-- The flat-results clause (`Glue.FlatK`): a `TailCalls` chain without `%6` that calls, `[0 a]`, `[1 k]`,
and the cons and `%7` of such parts. -/
def flatKB (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => (tailCallsW env (Nomm.cons p q) && sixCount (Nomm.cons p q) == 0 && !(Nomm.cons p q).pure) ||
      (flatKB env p && flatKB env q)
  | Nomm.n7 p q => (tailCallsW env (Nomm.n7 p q) && sixCount (Nomm.n7 p q) == 0 && !(Nomm.n7 p q).pure) ||
      (flatKB env p && flatKB env q)
  | Nomm.n0 a => a != 0
  | Nomm.n1 _ => true
  | nm => tailCallsW env nm && sixCount nm == 0 && !nm.pure

/-- `Glue.SevenRes`: `q` `TailCalls` without `%6`, or `p` a calling chain over `q` of `flatKB`. -/
def sevenRes (env : CallEnv) (p q : Nomm) : Bool :=
  (tailCallsW env q && sixCount q == 0) || (callChainB p && !p.pure && flatKB env q)

/-- `nextAnnG` with B24's `n7x` (`q` of the class with `SevenRes`) and `cpark` (a hinted head of the kind). -/
def nextAnnH (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => nextAnnB env (Nomm.cons p q) ||
      (nextAnnH env p && hinted env.cod p == some true && q.pure && shapeOK q) ||
      (hinted env.cod q == some true && p.pure && shapeOK p && headF p && nextAnnH env q) ||
      (hinted env.cod q == some true && hinted env.cod p == some true && callChainB p && nextAnnH env q)
  | Nomm.n10 a v r => nextAnnB env (Nomm.n10 a v r) ||
      (a != 0 && hinted env.cod v == some true && r.pure && shapeOK r && headF r && nextAnnH env v) ||
      (a != 0 && hinted env.cod v == some true && hinted env.cod r == some true && callChainB r &&
        nextAnnH env v) ||
      (a != 0 && hinted env.cod r == some true && v.pure && shapeOK v && sixCount v == 0 && nextAnnH env r)
  | Nomm.n7 p q => nextAnnB env (Nomm.n7 p q) || (pOK p && nextAnnH env q) ||
      (nextAnnH env p && nextAnnH env q && sevenRes env p q)
  | Nomm.n6 c a b => c.pure && shapeOK c && nextAnnH env a && nextAnnH env b
  | nm => nextAnnB env nm

/-- `HalfAnn` after B24: the `%10` top and `n7x` over a `q` of the class with `SevenRes`. -/
def halfAnnH (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => halfAnnB env (Nomm.n7 p q) ||
      ((pOK p || (p.pure && shapeOK p && tenShapeB p)) && halfAnnH env q) ||
      (nextAnnH env p && halfAnnH env q && sevenRes env p q)
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnH env a && halfAnnH env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnH env (Nomm.cons p q)
  | Nomm.n10 a v r => halfAnnB env (Nomm.n10 a v r) || nextAnnH env (Nomm.n10 a v r)
  | nm => halfAnnB env nm

def outT := inCls.filter fun nm => !halfAnnT cxEnv nm
def outH := inCls.filter fun nm => !halfAnnH cxEnv nm
def r7H := outH.filter (cat · == 3)

-- the real compiles and the members stay in
#guard ((dirW.filter fun (e, nm) => halfAnnH e nm).length, (memberEnvs.filter fun (e, nm) => halfAnnH e nm).length) =
  (164, 84)
-- aim 1 (the `%10` top): 217 more; with the rest of B24: 2,531 more
#guard (outT.length, BakeRun.tally (outT.map cat)) = (10961, [4640, 1848, 1141, 794, 2538, 0, 0])
#guard (outH.length, BakeRun.tally (outH.map cat)) = (8430, [4640, 1783, 714, 294, 999, 0, 0])
-- the `%7` row by its top: a cons (108); `[7 p q]`, `p` in `nextAnnH`, not a call chain (186)
#guard BakeRun.tally (r7H.map fun nm => match nm with
  | Nomm.n7 p q => if callChainB p then (if nextAnnH cxEnv q then 0 else 1) else (if nextAnnH cxEnv p then 5 else 2)
  | Nomm.cons _ _ => 3 | Nomm.n10 _ _ _ => 4 | _ => 6) = [0, 0, 0, 108, 0, 186, 0]
/-- The top of a nomm left: a cons whose hinted tail parks a pure head with `%6` (0) or without (1), a
pure tail (2), both parts hinted (3), another cons (4), not a cons (5). -/
def consK (nm : Nomm) : Nat := match nm with
  | Nomm.cons p q =>
    if hinted cxEnv.cod q == some true && p.pure then (if sixCount p != 0 then 0 else 1)
    else if q.pure then 2 else if hinted cxEnv.cod q == some true && hinted cxEnv.cod p == some true then 3 else 4
  | _ => 5
-- the map: both halves, a `%10` part, a `%7`'s first part, elsewhere, by `consK`
#guard [1, 2, 3, 4].map (fun c => BakeRun.tally ((outH.filter (cat · == c)).map consK)) =
  [[27, 0, 0, 1677, 0, 79, 0], [189, 0, 0, 0, 0, 525, 0], [108, 0, 0, 0, 0, 186, 0], [837, 0, 0, 0, 0, 162, 0]]
-- the flat-results clause, EXECUTED: the result under `%done` is flat at all 1,869 harness nomms of `flatKB`
def flatDone (nm : Nomm) : Bool :=
  match runLC (S := LS) (Map := FM) cxEnv Option.none nm (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM) with
  | some (nex, _) => nex.laz.fork.isEmpty && nex.laz.bond.all fun e => e.2.fork.isEmpty && e.2.bond.isEmpty
  | none => false
#guard ((inCls.filter fun nm => flatKB cxEnv nm).length, (inCls.filter fun nm => flatKB cxEnv nm && !flatDone nm).length) =
  (1869, 0)


/-! ## Track B25: the parked `%6` head (`NextAnn.six`, the named premise `ParkSix`)

B24's plan (lift `NextAnn` to `NextG7` at flat flag-free goals, its first need a pure `%6` at a flat goal
with an entry) is FALSE at the `%6`: `sixPath` is the first step of `sixNextLC` at a lazy goal (`+leap` 0,
`+kerf` 1, `+fork` 2, phase S 3), and `+fork` re-points the goal's entry (`insertHop`), which `NextG7`
forbids.  Witness: `[6 [0 2] [0 2] [0 3]]` (branches of `consShape`, in `NextG7` at every goal) at the flat
flag-free goal `[bunt ~ [2 [[this 5] ~]]]` (a pair bond) turns block 2 into `[hop 10]` (`bo` 3 -> 15); at
`[bunt ~ [2 [this 5]]]` it `+kerf`s (ops in front of block 2, no re-point).  The harness's parked `%6`
heads (behind a hinted tail at the top, `%done`: the split of `this` parks a `this` half) leap or
`+kerf` (472 and 3,304 of 3,776); at a pair bond 2,360 of them would fork.  So the `%6` head is asked
of the cons or `%10` that parks it: `NextAnn.six` (a `%6` head over branches of `SixBr`: pure `headF`, or
a calling chain), `Glue.ParkSix`.  With it 2,064 more of B22's 12,714 harness nomms are in `HalfAnn`
(8,430 -> 6,366): every parked pure `%6` head (`consK` 0) and 903 of the 1,677 cons with both parts
hinted.  Left outside the `%6` tests: `[7 p q]` with `p` a `%6` head at `q`'s flat results with an
entry (`[7 [6 [0 2] [0 2] [0 2]] [CALL CALL]]`, 672), a call chain at a `%10`'s results
(`[7 CALL [10 [6 [0 2]] CALL]]`, `FlatK` has no `%10`; 28), another `%7` (252), a cons with both parts
hinted (774): `restK`. -/

def sixPath (laz : Lazy LS) (q r : Nomm) : Nat :=
  match leap laz q r with
  | none => 9
  | some (some _) => 0
  | some none =>
    if !(Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond)) then
      if (whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess Lazy.noSoft laz) ||
          softFork Lazy.noSoft (fun _ => false) laz then 1 else 2
    else 3

def bondL (n : Need) : Lazy LS := Lazy.mk Sure.bunt [] [(2, Lazy.ofSure ⟨n, HoonSet.empty⟩)]
def lThis : Lazy LS := bondL (Need.this 5)
def lPair : Lazy LS := bondL (Need.pair (Need.this 5) Need.none)

/-- `Glue.SixBr`: pure `headF`, or a calling chain. -/
def sixBrB (x : Nomm) : Bool := (x.pure && shapeOK x && headF x) || (callChainB x && !x.pure)
/-- `NextAnn.six`'s head: `[6 c a b]`, `c` pure `shapeOK`, `a`, `b` of `SixBr`, pure or hinted. -/
def sixHeadB (env : CallEnv) : Nomm → Bool
  | Nomm.n6 c a b => c.pure && shapeOK c && sixBrB a && sixBrB b &&
      ((Nomm.n6 c a b).pure || hinted env.cod (Nomm.n6 c a b) == some true)
  | _ => false

/-- `nextAnnH` with `NextAnn.six` (at the cons and the `%10`). -/
def nextAnnJ (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => nextAnnB env (Nomm.cons p q) ||
      (nextAnnJ env p && hinted env.cod p == some true && q.pure && shapeOK q) ||
      (hinted env.cod q == some true && p.pure && shapeOK p && headF p && nextAnnJ env q) ||
      (hinted env.cod q == some true && hinted env.cod p == some true && callChainB p && nextAnnJ env q) ||
      (hinted env.cod q == some true && sixHeadB env p && nextAnnJ env q)
  | Nomm.n10 a v r => nextAnnB env (Nomm.n10 a v r) ||
      (a != 0 && hinted env.cod v == some true && r.pure && shapeOK r && headF r && nextAnnJ env v) ||
      (a != 0 && hinted env.cod v == some true && hinted env.cod r == some true && callChainB r &&
        nextAnnJ env v) ||
      (a != 0 && hinted env.cod v == some true && sixHeadB env r && nextAnnJ env v) ||
      (a != 0 && hinted env.cod r == some true && v.pure && shapeOK v && sixCount v == 0 && nextAnnJ env r)
  | Nomm.n7 p q => nextAnnB env (Nomm.n7 p q) || (pOK p && nextAnnJ env q) ||
      (nextAnnJ env p && nextAnnJ env q && sevenRes env p q)
  | Nomm.n6 c a b => c.pure && shapeOK c && nextAnnJ env a && nextAnnJ env b
  | nm => nextAnnB env nm

/-- `halfAnnH` over `nextAnnJ`. -/
def halfAnnJ (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => halfAnnB env (Nomm.n7 p q) ||
      ((pOK p || (p.pure && shapeOK p && tenShapeB p)) && halfAnnJ env q) ||
      (nextAnnJ env p && halfAnnJ env q && sevenRes env p q)
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnJ env a && halfAnnJ env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnJ env (Nomm.cons p q)
  | Nomm.n10 a v r => halfAnnB env (Nomm.n10 a v r) || nextAnnJ env (Nomm.n10 a v r)
  | nm => halfAnnB env nm

def outJ := inCls.filter fun nm => !halfAnnJ cxEnv nm

-- the real compiles and the members stay in; 2,064 more of B22's 12,714
#guard ((dirW.filter fun (e, nm) => halfAnnJ e nm).length, (memberEnvs.filter fun (e, nm) => halfAnnJ e nm).length) =
  (164, 84)
#guard (outJ.length, BakeRun.tally (outJ.map cat)) = (6366, [4640, 853, 525, 186, 162, 0, 0])
#guard [1, 2, 3, 4].map (fun c => BakeRun.tally ((outJ.filter (cat · == c)).map consK)) =
  [[0, 0, 0, 774, 0, 79, 0], [0, 0, 0, 0, 0, 525, 0], [0, 0, 0, 0, 0, 186, 0], [0, 0, 0, 0, 0, 162, 0]]

/-- the parked `%6` heads of the harness: heads of a top cons with a hinted tail -/
def sixHeads : List Nomm := inCls.filterMap fun nm => match nm with
  | Nomm.cons (Nomm.n6 c a b) q => if hinted cxEnv.cod q == some true then some (Nomm.n6 c a b) else none
  | _ => none
#guard (sixHeads.length,
  BakeRun.tally (sixHeads.map fun nm => match nm with | Nomm.n6 _ a b => sixPath lThis a b | _ => 8),
  BakeRun.tally (sixHeads.map fun nm => match nm with | Nomm.n6 _ a b => sixPath lPair a b | _ => 8)) =
  (3776, [472, 3304, 0, 0, 0, 0, 0], [472, 944, 2360, 0, 0, 0, 0])

/-- the re-pointing witness's state: block 1 `[don 0]` (the jump), block 2 `[hop 1]` (the bond) -/
def gW : Comp.Gen FM := { ((gen0 : Comp.Gen FM).emitted ⟨[], [], Termin.don 0⟩).emitted ⟨[], [], Termin.hop (jmp0 1)⟩
  with re := 6, tags := HoonMap.put (HoonMap.put HoonMap.empty 1 []) 2 [] }
def w6 : Nomm := Nomm.n6 (Nomm.n0 2) (Nomm.n0 2) (Nomm.n0 3)
/-- block 2 after the run of `w6` at `[bunt ~ [2 L]]`: a hop to a new block (re-pointed) -/
def repointW (L : Lazy LS) : Bool :=
  match runLC (S := LS) (Map := FM) cxEnv Option.none w6 (CGoalL.next L (jmp0 1)) [] gW with
  | some (_, g1) => (match HoonMap.get g1.blocks 2 with
      | some ⟨[], _, Termin.hop ⟨[], o1⟩⟩ => decide (gW.bo ≤ o1)
      | _ => false)
  | none => false
#guard (sixPath lPair (Nomm.n0 2) (Nomm.n0 3), repointW lPair, sixPath lThis (Nomm.n0 2) (Nomm.n0 3), repointW lThis) =
  (2, true, 1, false)

/-- what is left outside the `%6` tests, by its top: `[7 p q]` with `p` a `%6` head (0), a call chain
(1), other `p` (2); a cons with both parts hinted (3); other (4) -/
def restK (nm : Nomm) : Nat := match nm with
  | Nomm.n7 p _ => if sixHeadB cxEnv p then 0 else if callChainB p && !p.pure then 1 else 2
  | Nomm.cons p q => if hinted cxEnv.cod q == some true && hinted cxEnv.cod p == some true then 3 else 4
  | _ => 4
-- 1,726 = a `%6` head at a `%7`'s flat results 672, a call chain 28, another `p` 252; both parts hinted 774
#guard BakeRun.tally ((outJ.filter (cat · != 0)).map restK) = [672, 28, 252, 774, 0, 0, 0]

end Formalization.SkaModel.SccLoop.BakeDirCheck
