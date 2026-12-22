import checks.Glue.BakeDirDone
import lemmas.Ska.CompSixLSCheck
import checks.Sweep

/-!
# `DirFragDone`'s `+past-fork` row mapped, and a candidate class for it (track BP1, 2026-12-09)

B22's calling harness (`BakeDirDone`, section `where DirFragDone is asked`) leaves 6,366 nomms outside
`HalfAnn` after B25; 4,640 of them call in a `%6` test (`callInTest`, B22's `cat` 0): `DirFragDone` is
asked there because the test of `NextAnn.n6`, `NextAnn.six` and `HalfAnn.n6` is pure.  At a hinted test
the `%6` binds each branch's need at its own label after `+sect` (`pastFork`).  TEST ONLY.

* The map (aim 1).  The row is every harness nomm with a call in a `%6` test; its 4,896 sites (256 nomms
  hold two) all test the harness's call `[2 [0 3] [1 [1 0]]]`.  `sitesAt` follows `runLC` to each site
  (the cons's `+split` and `+past`, the `%7`'s second part first); `stepK` reads `sixNextLC`'s first steps
  there.  Under `%done` 352 (the nomm itself 16, a `%7`'s second part 336); phase S at an entry-free
  goal 3,440 (a cons's halves 2,768, a `%7`'s first part at the second's entry-free results 672); at a
  goal with an entry 1,104: a cons's head parked behind a hinted tail 944 (`+leap` 118, `+kerf` 826), a
  `%7`'s first part at results with an entry 160 (`+leap` 20, `+kerf` 40, `+fork` 100).  At every `%done`
  and phase-S site `+past-fork` returns one fork whose sides are bonds at their own labels, small, so
  `+lazy-shut` is not taken (`pastK`); `+fork` always shuts.
* The candidate (aim 2).  `tstB`, the mirror of `Glue.SixPart (fun _ => true)`
  (`lemmas/Glue/DirFrag.lean` since track B29, BP1 put it in `Ska/PastForkClass.lean`): the test pure of `shapeOK`, or a calling chain without `%6` that is
  not pure (`SixPart.call`'s kind), at `n6` and `six` of `NextAnn` and `n6` of `HalfAnn` (their test since track B29).  It keeps the 164
  real compiles and the 84 members, takes in 4,128 of the row (all in `nextAnnP`) and nothing outside it.
  The 512 left belong to the other rows of B25's `restK`: a cons with both parts hinted (288, the head a
  hinted cons), a `%7` whose first part is not a calling chain (224: at results with an entry 160, B25's
  `%7` row; over a `%10` or a two-call cons 64).
* The contract, EXECUTED (B26's `BakeDirSix.contract`, copied: `frame0`, the steps, the semantics).  On
  every 32nd of the 4,128 here, on all in `tools/sweeps/BakeDirPast.lean`: the frame of `NextGC0` at the
  24 entry-free goals at `cxEnv` and `cxEnvT6`; the sites' steps there (phase S, `+leap`, `+kerf`,
  `+fork`); the code of `S` and of `[7 S R]` (9 readers) under `%done` against `+mink` on 8 subjects, at
  three callees (`[1 0]`: the test's `yes`; `[1 1]`: `no`; `[0 1]`: by subject, or a crash).  No run fails.
-/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck.Past
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.BakeRun Formalization.SkaModel.SccLoop.BakeDirCheck Lazy

/-! ## The row: B22's harness nomms with a call in a `%6` test -/

/-- B25's `cat` 0 outside `halfAnnJ`: a call in a `%6` test (`callInTest`). -/
def row : List Nomm := outJ.filter (cat · == 0)

def getG : CM FM (Comp.Gen FM) := fun g => some (g, g)

/-- `runLC`'s cons case up to its parts: `q`'s goal and state, then `p`'s after `q`'s run and `+past`. -/
def consParts (env : CallEnv) (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (g0 : Comp.Gen FM) :
    Option ((CGoalL LS × Comp.Gen FM) × Option (CGoalL LS × Comp.Gen FM)) :=
  ((do
    let goal ← (match goal with
      | CGoalL.done => do
          let r ← re
          let o ← emit ⟨[], [], Termin.don r⟩
          pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
      | g => pure g : CM FM (CGoalL LS))
    match goal with
    | CGoalL.pick _ _ => do
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        let gq := CGoalL.next (ofSure Sure.bunt) (jmp0 o)
        let sq ← getG
        let pp := (do
          let nex2 ← runLC env sup q gq []
          let nex2 ← pastL env.cod nex2 p []
          let sp ← getG
          pure (CGoalL.next (ofSure Sure.bunt) nex2.th, sp) : CM FM (CGoalL LS × Comp.Gen FM)) sq
        pure ((gq, sq), pp.map (·.1))
    | CGoalL.next laz th => do
        let (hed, tel, o) ← splitL ⟨laz, th⟩
        let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q []
        let gq := CGoalL.next tel nexh.th
        let sq ← getG
        let pp := (do
          let nex2 ← runLC env sup q gq []
          let nex2 ← pastL env.cod nex2 p []
          let sp ← getG
          pure (CGoalL.next nexh.laz nex2.th, sp) : CM FM (CGoalL LS × Comp.Gen FM)) sq
        pure ((gq, sq), pp.map (·.1))
    | CGoalL.done => fun _ => Option.none) : CM FM _) g0 |>.map (·.1)

/-- A site: its position, `sup`, the `%6`, its goal and state. -/
abbrev Site := Nat × Option Nomm × Nomm × CGoalL LS × Comp.Gen FM

/-- The calling-test `%6` sites of a nomm as `runLC` reaches them: position 0 the nomm, 1 a cons's head, 2
its tail, 3 a `%7`'s first part (run at the second's results), 4 its second part (ten times the inner
position added); 9 not reached. -/
def sitesAt (env : CallEnv) : Option Nomm → Nomm → CGoalL LS → Comp.Gen FM → List Site
  | sup, Nomm.n6 c a b, goal, g => if ncalls c != 0 then [(0, sup, Nomm.n6 c a b, goal, g)] else []
  | sup, Nomm.cons p q, goal, g =>
    match consParts env sup p q goal g with
    | some ((gq, sq), pp) =>
      (sitesAt env sup q gq sq).map (fun x => (10 * x.1 + 2, x.2)) ++
      (match pp with
       | some (gp, sp) => (sitesAt env sup p gp sp).map (fun x => (10 * x.1 + 1, x.2))
       | none => [(9, sup, p, goal, g)])
    | none => [(9, sup, Nomm.cons p q, goal, g)]
  | sup, Nomm.n7 p q, goal, g =>
    (sitesAt env (some p) q goal g).map (fun x => (10 * x.1 + 4, x.2)) ++
      (match runLC (S := LS) (Map := FM) env (some p) q goal [] g with
       | some (nex, g') => (sitesAt env sup p nex.goal g').map (fun x => (10 * x.1 + 3, x.2))
       | none => [(9, sup, p, goal, g)])
  | _, _, _, _ => []

/-- The goal: 0 `%done`, 1 `%pick`, 2 `%next` entry-free, 3 `%next` with an entry; plus 10 when `this`-only. -/
def goalK : CGoalL LS → Nat
  | CGoalL.done => 0
  | CGoalL.pick _ _ => 1
  | CGoalL.next laz _ => (if (entries laz).isEmpty then 2 else 3) + (if thisOnly laz then 10 else 0)

/-- `sixNextLC`'s steps (its fuel 3): 0 `+leap`, 1 `+kerf`, 2 `+fork`, 3 phase S; 9 `+leap` crashes, 8 no fuel. -/
def sixSteps (q r : Nomm) : Nat → Lazy LS → List Nat
  | 0, _ => [8]
  | n + 1, laz => match leap laz q r with
    | Option.none => [9]
    | some (some (rest, _)) => 0 :: sixSteps q r n rest
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess noSoft laz) ||
            softFork noSoft (fun _ => false) laz then 1 :: sixSteps q r n (ofSure ⟨Need.this 0, HoonSet.empty⟩)
        else [2]
      else [3]

/-- A site's step: 0 `%done` (both branches at the goal, `+past-fork`, the test at `%pick`), 1 phase S at an
entry-free goal, 2 `+leap` first, 3 `+kerf` then phase S, 4 `+fork`, 5 phase S at a goal with an entry,
9 other. -/
def stepK (x : Site) : Nat :=
  match x.2.2.1, x.2.2.2.1 with
  | Nomm.n6 _ a b, CGoalL.next laz _ =>
    match sixSteps a b 3 laz with
    | [3] => if (entries laz).isEmpty then 1 else 5
    | 0 :: _ => 2
    | [1, 3] => 3
    | [2] => 4
    | _ => 9
  | Nomm.n6 _ _ _, _ => 0
  | _, _ => 9

/-- The lazy need `+past-fork` returns at a site whose step is `%done` or phase S: the one fork of `+sect`
with each branch bound at its own label.  Its fork count, entry count, whether each fork side is a bond at
its own label, and `+lazy-big` (then `+lazy-shut`). -/
def pastLazy (env : CallEnv) (x : Site) : Option (Lazy LS) :=
  match x.2.2.1, x.2.2.2.1 with
  | Nomm.n6 p q r, CGoalL.next laz th => ((do
      let o0 ← oo
      let o1 ← oo
      let (s0, s1) ← forkSure laz.sure th.there o0 o1
      let rid ← idM
      let rb := [rid]
      let condBefore ← getCond
      let nex1 ← runLC env x.2.1 r (CGoalL.next (ofSure s1) (jmp0 o1)) rb
      let condBetween ← getCond
      let nex0 ← runLC env x.2.1 q (CGoalL.next (ofSure s0) (jmp0 o0)) rb
      let (lazy, _, _) ← sect nex0 nex1 o0 o1 rb condBefore condBetween
      liftO (pastFork env.cod lazy p) : CM FM (Lazy LS)) x.2.2.2.2).map (·.1)
  | Nomm.n6 p q r, goal => ((do
      let nex1 ← runLC env x.2.1 r goal []
      let nex0 ← runLC env x.2.1 q goal []
      let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
      let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
      liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p) : CM FM (Lazy LS))
        x.2.2.2.2).map (·.1)
  | _, _ => none

/-- `pastLazy`'s shape: 0 one fork whose two sides are bonds at their own labels and small, 1 the same
but big (`+lazy-shut`), 2 another shape, 3 no run. -/
def pastK (env : CallEnv) (x : Site) : Nat :=
  match pastLazy env x with
  | some l => match l with
    | mk _ [((oy, mk _ [] [(by', _)]), (on, mk _ [] [(bn, _)]))] [] =>
      if oy == by' && on == bn then (if lazyBig (softLess noSoft l) then 1 else 0) else 2
    | _ => 2
  | none => 3

def sitesTop (env : CallEnv) (nm : Nomm) : List Site := sitesAt env Option.none nm CGoalL.done gen0

/-- A tally of the codes 0 to 9. -/
def tl10 (l : List Nat) : List Nat := (List.range 10).map fun c => (l.filter (· == c)).length

/-- The nonzero counts of the codes below 10,000. -/
def tlN (l : List Nat) : List (Nat × Nat) :=
  ((l.eraseDups.mergeSort (· ≤ ·)).map fun c => (c, (l.filter (· == c)).length))


/-- The sites of the row, as `runLC` reaches them under `%done` from `gen0`. -/
def rowSites : List Site := row.flatMap (sitesTop cxEnv)

/-- A site's row of the map: 1,000 times the position, 10 times the goal, plus the step. -/
def siteK (x : Site) : Nat := 1000 * x.1 + 10 * goalK x.2.2.2.1 + stepK x

-- the row: every harness nomm with a call in a `%6` test; 4,896 sites (256 nomms hold two); every test is
-- the harness's call `[2 [0 3] [1 [1 0]]]` itself
#guard (row.length, (inCls.filter callInTest).length, rowSites.length,
  tlN (row.map fun nm => (sitesTop cxEnv nm).length)) = (4640, 4640, 4896, [(1, 4384), (2, 256)])
#guard rowSites.all fun x => match x.2.2.1 with | Nomm.n6 c _ _ => nstr c == "CALL" | _ => false
-- the map by position, goal and step: the nomm itself under `%done` 16; a cons's head at its entry-free
-- `this`-only half 912 (phase S), parked behind a hinted tail (an entry) 944 (`+leap` 118, `+kerf` 826);
-- a cons's tail at its half 1,856 (phase S); a `%7`'s first part at the second's results: entry-free 672
-- (phase S), with an entry 160 (`+leap` 20, `+kerf` 40, `+fork` 100); a `%7`'s second part under `%done` 336
#guard tlN (rowSites.map siteK) =
  [(0, 16), (1121, 912), (1132, 118), (1133, 826), (2121, 1856), (3021, 560), (3032, 20), (3033, 40), (3034, 100),
   (3121, 112), (4000, 336)]
-- `+past-fork` at the 352 `%done` and 3,440 phase-S sites: one fork, each side a bond at its own label,
-- small (no `+lazy-shut`)
#guard tlN ((rowSites.filter fun x => stepK x ≤ 1).map fun x => 10 * stepK x + pastK cxEnv x) = [(0, 352), (10, 3440)]

/-! ## The candidate: the `%6` test of the class widened to a hinted calling chain -/

/-- `Glue.SixPart (fun _ => true)` (`lemmas/Glue/DirFrag.lean`): pure `shapeOK` (the test of `NextAnn.n6`, `six`,
`HalfAnn.n6` before track B29), or a calling chain without `%6` that is not pure (`callChainB`, `SixPart.call`). -/
def tstB (c : Nomm) : Bool :=
  (c.pure && shapeOK c) || (callChainB c && !c.pure)

/-- `sixHeadB` over `tstB`. -/
def sixHeadP (env : CallEnv) : Nomm → Bool
  | Nomm.n6 c a b => tstB c && sixBrB a && sixBrB b &&
      ((Nomm.n6 c a b).pure || hinted env.cod (Nomm.n6 c a b) == some true)
  | _ => false

/-- `nextAnnJ` with the test of `n6` and of `six` over `tstB`. -/
def nextAnnP (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => nextAnnB env (Nomm.cons p q) ||
      (nextAnnP env p && hinted env.cod p == some true && q.pure && shapeOK q) ||
      (hinted env.cod q == some true && p.pure && shapeOK p && headF p && nextAnnP env q) ||
      (hinted env.cod q == some true && hinted env.cod p == some true && callChainB p && nextAnnP env q) ||
      (hinted env.cod q == some true && sixHeadP env p && nextAnnP env q)
  | Nomm.n10 a v r => nextAnnB env (Nomm.n10 a v r) ||
      (a != 0 && hinted env.cod v == some true && r.pure && shapeOK r && headF r && nextAnnP env v) ||
      (a != 0 && hinted env.cod v == some true && hinted env.cod r == some true && callChainB r &&
        nextAnnP env v) ||
      (a != 0 && hinted env.cod v == some true && sixHeadP env r && nextAnnP env v) ||
      (a != 0 && hinted env.cod r == some true && v.pure && shapeOK v && sixCount v == 0 && nextAnnP env r)
  | Nomm.n7 p q => nextAnnB env (Nomm.n7 p q) || (pOK p && nextAnnP env q) ||
      (nextAnnP env p && nextAnnP env q && sevenRes env p q)
  | Nomm.n6 c a b => tstB c && nextAnnP env a && nextAnnP env b
  | nm => nextAnnB env nm

/-- `halfAnnJ` over `nextAnnP`, with the test of `n6` over `tstB`. -/
def halfAnnP (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => halfAnnB env (Nomm.n7 p q) ||
      ((pOK p || (p.pure && shapeOK p && tenShapeB p)) && halfAnnP env q) ||
      (nextAnnP env p && halfAnnP env q && sevenRes env p q)
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (tstB c && halfAnnP env a && halfAnnP env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnP env (Nomm.cons p q)
  | Nomm.n10 a v r => halfAnnB env (Nomm.n10 a v r) || nextAnnP env (Nomm.n10 a v r)
  | nm => halfAnnB env nm

/-- The row's nomms the candidate takes in, and the others. -/
def inP : List Nomm := row.filter fun nm => halfAnnP cxEnv nm
def outP : List Nomm := row.filter fun nm => !halfAnnP cxEnv nm

/-- B22's `cat` without the `%6` test: both halves of a cons call 1, a `%10` part 2, a `%7`'s first part 3. -/
def catR (nm : Nomm) : Nat :=
  if bothCall nm then 1 else if callInTen nm then 2 else if callInSeven nm then 3 else 4

/-! ## The contract (B26's `BakeDirSix.contract`, copied: the frame, the site's step, the semantics) -/

/-- `cxEnv` with the callee's need `this` (`BakeDirHot.cxEnvT`). -/
def cxEnvT6 : CallEnv := { cxEnv with need := fun b => if b = cxBell then some NeedOrd.this else none }

/-- The entry-free goals: `ofSure` of the six sures, two jumps, two states. -/
def goals0 : List (Lazy LS × Jmp × Comp.Gen FM) :=
  LSXCheck.sures.flatMap fun s => LSXCheck.jumps.flatMap fun th => SixCheck.statesH.map fun g => (Lazy.ofSure s, th, g)

/-- `NextGC0`'s frame at one run (B26's `frame0`): 0 holds, 1 no run, 2 `re`/`bo`/`drop`, 3 an old block
changed, 4 a new block out of range or jumping past `bo`, 5 the jump at an entry, 6 the jump neither the
goal's nor new, 7 a result entry not new. -/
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

/-- The readers `R` of `[7 S R]` (B26's): `S` runs at `R`'s result; `none` is `S` alone under `%done`. -/
def readers : List (Option Nomm) :=
  [none, some (Nomm.n0 1), some (Nomm.n0 2), some (Nomm.n0 3), some (Nomm.n0 4), some (Nomm.n0 5),
   some (Nomm.n0 6), some (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)), some (Nomm.cons (Nomm.n0 5) (Nomm.n0 2)),
   some (Nomm.cons (Nomm.n0 3) (Nomm.n0 2))]

def subs6 : List Noun :=
  [A 3, C (A 0) (A 1), C (A 1) (A 0), C (A 0) (C (A 1) (A 2)), C (C (A 0) (A 1)) (A 1),
   C (A 1) (C (A 0) (A 0)), C (C (A 1) (A 0)) (C (A 0) (A 1)), C (C (C (A 0) (A 1)) (A 0)) (C (A 1) (A 0))]

/-- The callees the semantics runs: `[1 0]` (the harness's, the test's `yes`), `[1 1]` (`no`), `[0 1]` (the
call's subject `[0 3]` itself: `yes`, `no` or a crash by subject). -/
def callees : List Noun := [cxFol, C (A 1) (A 1), C (A 0) (A 1)]
def bellOf (k : Noun) : Bell := ⟨Sock.mk Cape.no (A 0), k⟩
/-- `cxEnvT6` at the callee `k`. -/
def envOf (k : Noun) : CallEnv :=
  { cxEnvT6 with need := fun b => if b = bellOf k then some NeedOrd.this else none
                 cod := fun b => if b = bellOf k then some false else none }
/-- The harness's call `cxY` with the callee `k`. -/
def swapCall (k : Noun) : Nomm → Nomm
  | Nomm.cons p q => Nomm.cons (swapCall k p) (swapCall k q)
  | Nomm.n7 p q => Nomm.n7 (swapCall k p) (swapCall k q)
  | Nomm.n5 p q => Nomm.n5 (swapCall k p) (swapCall k q)
  | Nomm.n10 a p q => Nomm.n10 a (swapCall k p) (swapCall k q)
  | Nomm.n6 c a b => Nomm.n6 (swapCall k c) (swapCall k a) (swapCall k b)
  | Nomm.n3 p => Nomm.n3 (swapCall k p)
  | Nomm.n4 p => Nomm.n4 (swapCall k p)
  | Nomm.n2 p q info => if info = some (cxBell, Option.none) then
      Nomm.n2 (swapCall k p) (Nomm.n1 k) (some (bellOf k, Option.none)) else Nomm.n2 (swapCall k p) q info
  | nm => nm

/-- Per callee and reader: the steps of the compile's sites under `%done` (`stepK`), and per subject the
run's code (`runOne`: 0 agrees with `+mink`) and whether `+mink` gives a value. -/
def sem (nm : Nomm) : List (List Nat × List (Nat × Bool)) :=
  callees.flatMap fun k =>
    let env := envOf k
    let s := swapCall k nm
    readers.map fun r =>
      let w := match r with | some r => Nomm.n7 s r | none => s
      let steps := (sitesAt env Option.none w CGoalL.done gen0).map stepK
      let val := fun x => match minkF libRow (A 0) fuel [] x (folOf w) with | some (Tone.zero _) => true | _ => false
      match finishLFC (S := LS) (Map := FM) env w NeedOrd.this Cape.no (fun n => (n, [])) with
      | some st => (steps, subs6.map fun x => (runOne env.need (folOf w) st x, val x))
      | none => (steps, [(7, false)])

/-- The contract at a list of nomms, in one pass: the frame codes at `cxEnv` and at `cxEnvT6` over the 24
goals, the sites' steps there (`stepK`), the sites' steps of the semantics' compiles, the codes of their
runs, the runs with a value, and those at a compile with a site at a goal with an entry (steps 2 to 5). -/
def contract (nms : List Nomm) :
    List Nat × List Nat × List Nat × List Nat × List Nat × Nat × Nat :=
  let sems := nms.flatMap sem
  let runs := (sems.map (·.2)).flatten
  (tl10 (nms.flatMap fun nm => goals0.map fun (L, th, g) => frame0 cxEnv nm L th g),
   tl10 (nms.flatMap fun nm => goals0.map fun (L, th, g) => frame0 cxEnvT6 nm L th g),
   tl10 (nms.flatMap fun nm => goals0.flatMap fun (L, th, g) =>
     (sitesAt cxEnv Option.none nm (CGoalL.next L th) g).map stepK),
   tl10 (sems.flatMap (·.1)), tl10 (runs.map (·.1)), (runs.filter (·.2)).length,
   ((sems.filter fun s => s.1.any fun k => decide (2 ≤ k) && decide (k ≤ 5)).flatMap (·.2) |>.filter (·.2)).length)


-- the candidate keeps the real compiles and the members, takes in 4,128 of the row (all in `nextAnnP`, so
-- the frame is asked of each) and nothing else; the 512 left are other rows (`catR`, `restK`): a cons with
-- both parts hinted 288, a `%7` whose first part is not a calling chain 224
#guard ((dirW.filter fun (e, nm) => halfAnnP e nm).length, (memberEnvs.filter fun (e, nm) => halfAnnP e nm).length,
  (inCls.filter fun nm => !halfAnnP cxEnv nm).length) = (164, 84, 2238)
#guard (inP.length, inP.all (nextAnnP cxEnv), tlN (outP.map fun nm => 10 * catR nm + restK nm)) =
  (4128, true, [(12, 16), (13, 288), (22, 112), (32, 96)])
-- the sites taken in (4,384): `%done` 352, phase S at entry-free goals 3,088, parked 944 (`+leap` 118,
-- `+kerf` 826); left out (512): a cons's tail 288 (phase S), a `%7`'s first part at entry-free results 64
-- and at results with an entry 160 (B25's `%7` row)
#guard (tlN ((inP.flatMap (sitesTop cxEnv)).map siteK), tlN ((outP.flatMap (sitesTop cxEnv)).map siteK)) =
  ([(0, 16), (1121, 912), (1132, 118), (1133, 826), (2121, 1568), (3021, 496), (3121, 112), (4000, 336)],
   [(2121, 288), (3021, 64), (3032, 20), (3033, 40), (3034, 100)])

-- the contract on every 32nd of the 4,128 (the full run: `tools/sweeps/BakeDirPast.lean`): the frame holds
-- at all 3,096 runs at each env; the sites' steps at the 24 goals; the sites' steps of the 3,870 compiles of
-- the semantics; all 30,960 runs agree with `+mink`, 9,366 give a value, 1,696 of those at a compile
-- with a site at a goal with an entry
#guard contract (Formalization.Sweep.stride 32 inP) =
  ([3096, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3096, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2728, 32, 260, 76, 0, 0, 0, 0, 0],
   [3, 3315, 48, 276, 228, 0, 0, 0, 0, 0], [30960, 0, 0, 0, 0, 0, 0, 0, 0, 0], 9366, 1696)

end Formalization.SkaModel.SccLoop.BakeDirCheck.Past
