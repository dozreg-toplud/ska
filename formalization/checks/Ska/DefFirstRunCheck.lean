import checks.Ska.GoalRegCheck
import checks.Ska.RawStGenCheck
import checks.Ska.RawInvRegCheck
import lemmas.Ska.RawInvCLSpec

/-! # `DefFirst`'s run invariant in liveness form, EXECUTED (track O49, TEST ONLY)

`Compiler.optTotal_finishLFCS2_treap` (`Ska/TotInvFinish.lean`) asks `Opt.DefFirst c.blocks` of the
straight; `Raw.defFirst_of_live` (`Ska/RawInvBase.lean`) gives it when no register with a definition
is live at block `0`.  Liveness here is the least solution of the equations (`liveArrK`: `rfM` the
registers a block reads first, `defM` the ones it defines, `K` the kills of `Raw.LiveK`).  Executed at
the start and end of EVERY sub-run of `runLCS2` (`GoalRegCheck.runG`: every recursive call, the runs
of `+call` and of `%6` included) at the 501 records of `GoalRegCheck` (the registered corpus, sets
257 / 171 / 55 / 18), and at every stage of the finish (`stages`: the text of `finishLFCS2` at
`pes = ~`).  The forms, at a goal or answer `[%next laz th]` of a state (`%pick`: both targets with
no kills; `%done`: nothing live):

* (A) a register live at `th.there` with a definition is in `laz`; (R) the same, root only; (N) no
  register with a definition is live there; (S) every live register is in `laz`;
* (LC) track D's relational `Raw.LiveC` modulo `unproxy` (`unpL`, as `Raw.unpM`): a register live at
  the answer's target, each entry of its tree defining its need first (`killsOf`, `Raw.lazK`), is
  live at the goal's target with the goal's tree's kills, before the run;
* (LCS) (LC) with the soft kills of each state too (`softK`: each soft call's head first defines its
  req needs, the virtual parameters `softV` of `DPV`, which `+soft-emit` defines there);
* (LCO) (LCS), or the register is an ORPHAN after the run (`orphans`: below `re`, no definition, of no
  node of the answer's tree, of no req need).

**Results.**  At every sub-run (`fails`, guarded; (A), (R), (S) and the raw forms in scratch runs):
(A), (R), (N) at every goal and every answer: 0 failures; (S) fails at EVERY record (registers live but not yet needed); (LC)
fails at 14 / 70 / 20 / 8 records (raw: 41 / 76 / 32 / 8); (LCS) at 0 / 0 / 2 / 0 (raw: 41 / 48 /
24 / 6); (LCO): 0.  So (N) holds but does not compose (a register of a lazy entry's need, live at the
target on a path avoiding the entry, is defined there by `+coerce-lazy`); the composing form is
(LCO), modulo `unproxy`, with the soft kills and the orphans.  The orphans: in the two `%mean`
compiles where (LCS) fails (the smaller one: 5,282 characters of nomm, entry `49`, register `r2`),
block `7` hops to the join `10` passing `r2`, which nothing defines; it is reached from the entry
`49` only through `23 → .. → 13` (a `%cal`) `→ 12 → 5 → 6 → 3 → 2 → 11`, and `11` is `brz r1`
choosing `7` on the value of `r1` for which `24` (`brn r1`) went to the crash `22`, not to `23`: an
infeasible path, so the read is harmless (no definition, `DefFirst` does not see it).
At the finish (`tallyF`, guarded): the orphan form at the end of the run, (N) after the run, the
form after `+coerce-lazy` (live with the soft kills: undefined and no req register), (N) modulo
`unproxy` after `+soft-done` and after the immediates, (N) raw after each, `DefFirst` of the
straight: 0 failures; nothing live with the tree's and the soft kills fails at the 2 orphans, with
the tree's kills only at 14 / 70 / 20 / 8.  Track O49c: the four state facts of `Raw.DFCoEnd` at the
end of the run (`defLt`, `unp`, `into`, `ent`, which the proof of the stage `coerce` reads): 0
failures.  Track O49d: `+soft-emit` reads each req SOURCE at its soft call's head, which the soft-kill
forms do not see; with each head reading its sources after its body (`srcRd`), the form after
`+coerce-lazy` [16] and the orphan form at the run's end [17]: 0 failures, at the 139 records
(35 / 76 / 18 / 10) whose soft map has a req where `+soft-done` starts [18].  Track O49g: the
structural facts `Raw.SoftSese` of every soft entry (the head hops to the key; the entry is outside the
region from the key to `last`; jumps into the region or `last` come from the region or the head; jumps
into `plain` come from `last`): 0 failures at the run's end [24], where `+soft-done` starts [25], and
after every entry (in `invB`, [22]); the facts `+coerce-soft` needs where it starts, at `g4` and
the input need `(bake nedF).1` [26]: 0 failures.  Track O49h: THE REGION of `+soft-emit` (`regionW`,
[27]): at every entry with tries whose `+soft-free` holds, before the entry, no try register is live
at the key with the try registers killed at `last`, in the virtual form of the entries after it,
modulo `unproxy`, every block's end counted (what `+soft-free`, reading bodies only, does not see):
0 failures, at every record with tries (14 / 42 / 6 / 6, the failures of its cover [28]).

**Guards** (track O49h): this file is the RUNNER (every definition, and the small `ex1`); `fails` and
`tallyF` take the tests and the stages to run, and three guard files import it, each under a minute:
`DefFirstRunFormCheck.lean` (tests 0-3, stages 0-10), `DefFirstRunEndCheck.lean` (test 4, stages
11-21), `DefFirstRunSoftCheck.lean` (test 5, stages 22-28). -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.GoalRegCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk blocks bit maskOf allDefsM reach)
open Formalization.Compiler (TreapMap)
open Lazy

/-- `m` without the bits of `d` -/
def minus (m d : Nat) : Nat := m ^^^ (m &&& d)

/-- the registers block `b` reads before it defines them (`Raw.BlockRF`) -/
def rfM (b : Blob) : Nat :=
  let add (d m r : Nat) : Nat := if d.testBit r then m else m ||| bit r
  let c := b.body.foldl (fun (c : Nat × Nat) op =>
    ((match Opt.aliasDst op with | some x => c.1 ||| bit x | none => c.1),
     (Opt.aliasReads op).foldl (add c.1) c.2)) (0, 0)
  minus ((Opt.finRegs b.fin).foldl (add c.1) c.2) (maskOf b.par)

/-- the definitions of `b` (`Opt.blockDefs`) -/
def defM (b : Blob) : Nat := maskOf (Opt.blockDefs b)

/-- one pass of the liveness equations with the kills (`Raw.LiveK`: the block at `x` first defines
its kills), in label order, over each block's (label, registers read first, kills, definitions,
jump targets); `true` if a set grew -/
def livePass (info : List (Nat × Nat × Nat × Nat × List Nat)) (L : Array Nat) : Array Nat × Bool :=
  info.foldl (fun (c : Array Nat × Bool) (p : Nat × Nat × Nat × Nat × List Nat) =>
    let out := p.2.2.2.2.foldl (fun m t => m ||| c.1.getD t 0) 0
    let v := minus (p.2.1 ||| minus out p.2.2.2.1) p.2.2.1
    if v == c.1.getD p.1 0 then c else (c.1.setIfInBounds p.1 v, true)) (L, false)

/-- the live sets of every label, `none` when the fuel runs out -/
def liveGo (info : List (Nat × Nat × Nat × Nat × List Nat)) : Nat → Array Nat → Option (Array Nat)
  | 0, _ => none
  | n + 1, L => let r := livePass info L; if r.2 then liveGo info n r.1 else some r.1

/-- `Raw.LiveK` with the kills `K` at every label (`Raw.Live` at `K = 0`) -/
def liveArrK (a : Blk) (K : Nat → Nat) : Option (Array Nat) :=
  let info := (blocks a).map fun (o, b) =>
    (o, rfM b, K o, defM b, (Opt.getJmps b.fin).map (·.there))
  liveGo info (4 * a.size + 4) (Array.replicate a.size 0)

def liveArr (a : Blk) : Option (Array Nat) := liveArrK a fun _ => 0

/-- the registers of every node of a lazy tree -/
def treeM (laz : Lazy LS) : Nat := maskOf ((nodes 0 0 laz).flatMap fun e => regsB e.2.2.ned)

/-- the registers of the root of a lazy tree -/
def rootM (laz : Lazy LS) : Nat := maskOf (regsB laz.sure.ned)

/-- the forms: `0` (A), `1` (R), `2` (N), `3` (S) -/
def allowed (form : Nat) (laz : Lazy LS) : Nat :=
  match form with
  | 0 => treeM laz
  | 1 => rootM laz
  | _ => if form == 3 then treeM laz else 0

/-- the form `form` at the goal `goal` of the blocks `bl` (`false` when the fuel runs out) -/
def formB (form : Nat) (bl : TM Blob) (goal : CGoalL LS) : Bool :=
  let a := mkBlk (TreapMap.tap bl)
  match liveArr a with
  | none => false
  | some L =>
    let D := allDefsM a
    let okAt (t T : Nat) : Bool := minus (if form == 3 then L.getD t 0 else L.getD t 0 &&& D) T == 0
    match goal with
    | CGoalL.next laz th => okAt th.there (allowed form laz)
    | CGoalL.pick z o => okAt z.there 0 && okAt o.there 0
    | CGoalL.done => true

/-- (N) at the label `e` -/
def nB (bl : TM Blob) (e : Nat) : Bool := formB 2 bl (CGoalL.next (ofSure Sure.bunt) (jmp0 e))

/-- the kills of a tree at `o` (`Raw.lazK`): each node's label, its sure need's registers -/
def killsOf (o : Nat) (laz : Lazy LS) : Nat → Nat :=
  let l := (nodes o 0 laz).map fun e => (e.1, maskOf (regsB e.2.2.ned))
  fun x => l.foldl (fun m p => if p.1 == x then m ||| p.2 else m) 0

/-- the kills of the soft map: at each entry's head the registers of its req needs (the virtual
parameters `softV` of `DownParVFin.lean`, which `+soft-emit` defines there) -/
def softK (sf : TM SoftCall) : Nat → Nat :=
  let l := (TreapMap.tap sf).map fun (_, c) => (c.head, maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2))
  fun x => l.foldl (fun m p => if p.1 == x then m ||| p.2 else m) 0

/-- the blocks of `g` read modulo `unproxy` as a list (`Raw.unpM g` by `get_mapVals`, the proxy map
looked up in its list: faster than the treap) -/
def unpL (g : Comp.Gen TM) : List (Nat × Blob) :=
  let c := TreapMap.tap g.cond
  let u : Nat → Nat := fun r => match c.lookup r with | some e => e.1 | Option.none => r
  (TreapMap.tap g.blocks).map fun (k, b) => (k, renBlob u b)

/-- the registers `LiveK (O ∪ lazK th.there laz) th.there` of a goal in the blocks `l` with the outer
kills `O` (`Raw.GLiveKL`): at both targets of `%pick`, nothing at `%done`; `none` when the fuel runs
out -/
def gLiveO (O : Nat → Nat) (l : List (Nat × Blob)) : CGoalL LS → Option Nat
  | CGoalL.next laz th =>
    (liveArrK (mkBlk l) (fun x => O x ||| killsOf th.there laz x)).map fun L => L.getD th.there 0
  | CGoalL.pick z o =>
    (liveArrK (mkBlk l) O).map fun L => L.getD z.there 0 ||| L.getD o.there 0
  | CGoalL.done => some 0

def gLive (l : List (Nat × Blob)) : CGoalL LS → Option Nat := gLiveO (fun _ => 0) l

/-- the ORPHANS of a state (its blocks modulo `unproxy` `l`) at an answer: registers below `re` with
no definition, of no node of the answer's tree and of no req need of a soft call -/
def orphans (s : GenSf TM) (l : List (Nat × Blob)) (nex : NextL LS) : Nat :=
  let D := allDefsM (mkBlk l)
  let R := (TreapMap.tap s.soft).foldl (fun m (_, c) =>
    m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
  minus (minus (minus ((1 <<< s.g.re) - 1) D) (treeM nex.laz)) R

/-- (LCO) `lcsB` modulo `unproxy`, a register live after the run that the goal may not leave live
being an orphan after it -/
def lcoB (goal : CGoalL LS) (s0 s1 : GenSf TM) (nex : NextL LS) : Bool :=
  let l1 := unpL s1.g
  match gLiveO (softK s1.soft) l1 nex.goal, gLiveO (softK s0.soft) (unpL s0.g) goal with
  | some m1, some m0 => minus (minus m1 m0) (orphans s1 l1 nex) == 0
  | _, _ => false

/-- (LCS) `lcB` with the soft kills of each state as outer kills -/
def lcsB (unp : Bool) (goal : CGoalL LS) (s0 s1 : GenSf TM) (nex : NextL LS) : Bool :=
  let b0 := if unp then unpL s0.g else TreapMap.tap s0.g.blocks
  let b1 := if unp then unpL s1.g else TreapMap.tap s1.g.blocks
  match gLiveO (softK s1.soft) b1 nex.goal, gLiveO (softK s0.soft) b0 goal with
  | some l1, some l0 => minus l1 l0 == 0
  | _, _ => false

/-- (LC) track D's relational spec `Raw.LiveC` at no outer kills, on the blocks as they are
(`unp = false`) or read modulo `unproxy` (`Raw.unpM`, `unp = true`): a register live at the
answer's target with its tree's kills, after the run, is one the goal may leave live, before -/
def lcB (unp : Bool) (goal : CGoalL LS) (g0 g1 : Comp.Gen TM) (nex : NextL LS) : Bool :=
  let b0 := if unp then unpL g0 else TreapMap.tap g0.blocks
  let b1 := if unp then unpL g1 else TreapMap.tap g1.blocks
  match gLive b1 nex.goal, gLive b0 goal with
  | some l1, some l0 => minus l1 l0 == 0
  | _, _ => false

/-- all the forms: `[0]` none; `[1]` (N) at every goal and `[2]` at every answer; `[3]` (LC) modulo
`unproxy`; `[4]` (LCS) modulo `unproxy`; `[5]` (LCO) -/
def tests : List (PreT × PostT) :=
  [(noP, noQ),
   (fun _ _ g st => formB 2 st.g.blocks g, noQ),
   (noP, fun _ _ _ _ nex st' => formB 2 st'.g.blocks (CGoalL.next nex.laz nex.th)),
   (noP, fun _ _ g st nex st' => lcB true g st.g st'.g nex),
   (noP, fun _ _ g st nex st' => lcsB true g st st' nex),
   (noP, fun _ _ g st nex st' => lcoB g st st' nex)]

/-- per test of `ts`, whether `runG` answers at the record -/
def runsAt (ts : List Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d => ts.map fun i => match tests[i]? with
    | some (P, Q) => (runG P Q (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0)).isSome
    | Option.none => false

/-- the four sets of the registered corpus as (records, environment, `snd`) -/
def sets : List (List RegRec × (RegRec → DoneRec → Dec → CallEnv) × (Nomm → NeedOrd → Bool)) :=
  [(HintRegCheck.regs, HintRegCheck.envG, HintRegCheck.snd),
   (HintSoftCheck.regs, HintSoftCheck.envG, HintSoftCheck.snd),
   (HintSoftCheck.regsM, HintSoftCheck.envM, HintSoftCheck.sndM),
   (HintSoftCheck.regsO, HintSoftCheck.envO, HintSoftCheck.sndO)]

/-- per set: records, and per test of `ts` the records where `runG` does not answer (only the tests
of `ts` are run, so the guard files split the tests between them) -/
def fails (ts : List Nat) : List (Nat × List Nat) :=
  sets.map fun (rs, env, snd) =>
    let xs := rs.map fun g => runsAt ts (env g) snd g.d
    (rs.length, (List.range ts.length).map fun i => (xs.filter fun l => !(l.getD i false)).length)

/-- (track O49d) the blocks with each soft call's head reading its req sources after its body (a
`%cel` of each: a read, no definition), as `+soft-emit` will read them there -/
def srcRd (sf : TM SoftCall) (bl : TM Blob) : TM Blob :=
  (TreapMap.tap sf).foldl (fun m (_, c) => match HoonMap.get m c.head with
    | some b => HoonMap.put m c.head { b with body := b.body ++ c.req.map fun p => Pole.cel p.1 }
    | Option.none => m) bl

/-- (track O49e) the VIRTUAL blocks of `+soft-emit` (`Raw.vOpsL`): each head, after its body, reads
the req sources of its soft calls (a `%cel` of each), then defines the registers of their req needs
(an `%imm` each), as the ops of `+soft-cut` will; no kill at the head -/
def virtRd (cs : List SoftCall) (bl : TM Blob) : TM Blob :=
  let add (f : SoftCall → List Pole) (bl : TM Blob) : TM Blob :=
    cs.foldl (fun m c => match HoonMap.get m c.head with
      | some b => HoonMap.put m c.head { b with body := b.body ++ f c }
      | Option.none => m) bl
  add (fun c => c.req.flatMap fun p => (flattenNeed p.2).map fun y => Pole.imm (A 0) y)
    (add (fun c => c.req.map fun p => Pole.cel p.1) bl)


/-- (track O49g) the labels reached from `o` before `las` (`Raw.SoftReg`), by jumps -/
def regL (bl : TM Blob) (las : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, i :: todo, seen =>
    if i = las ∨ i ∈ seen then regL bl las n todo seen else
    match HoonMap.get bl i with
    | some b => regL bl las n ((Opt.getJmps b.fin).map (·.there) ++ todo) (i :: seen)
    | Option.none => regL bl las n todo (i :: seen)

/-- (track O49g) the structural facts of `Raw.SoftInv` at each remaining entry `(o, c)` (`Raw.SoftSese`):
the head hops to the key; the run's entry `e` is not in the region from the key before `last`, nor
`last` nor `plain`; every jump into the region or into `last` comes from the region or is the head's
into the key; every jump into `plain` comes from `last`; (track O49j) the head is not `last` and not
in the region -/
def sB (e : Nat) (cs : List (Nat × SoftCall)) (bl : TM Blob) : Bool :=
  let L := TreapMap.tap bl
  let F := 4 * L.length + 4
  cs.all fun (o, c) =>
    let R := regL bl c.last F [o] []
    (match HoonMap.get bl c.head with
      | some b => match b.fin with
        | Termin.hop j => j.there == o
        | _ => false
      | Option.none => false) &&
    c.head != c.last && !(R.contains c.head) &&
    !(R.contains e) && e != c.last && e != c.plain &&
    L.all fun (k, b) => (Opt.getJmps b.fin).all fun j =>
      (!(R.contains j.there || j.there == c.last) || R.contains k || (k == c.head && j.there == o)) &&
      (j.there != c.plain || k == c.last)

/-- (track O49f) the live part of `Raw.SoftInv` at a state with the calls `cs` still to emit: every
register live at `e` in the virtual blocks of `cs` is below `re`, undefined (modulo `unproxy`), and no
req register of `cs`; (track O49g) the structural part, `sB` -/
def invB (e : Nat) (cs : List (Nat × SoftCall)) (g : Comp.Gen TM) : Bool :=
  let D := allDefsM (mkBlk (TreapMap.tap (unpM g)))
  let R := cs.foldl (fun m (_, c) => m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
  (liveArr (mkBlk (unpL { g with blocks := virtRd (cs.map Prod.snd) g.blocks }))).any
    (fun L => (L.getD e 0 &&& (D ||| R)) == 0 && L.getD e 0 >>> g.re == 0) && sB e cs g.blocks

/-- (track O49f) `+soft-done` entry by entry: `invB` after every entry (`Raw.DFStages.softTry` at the
entries with tries, `Raw.softInv_noTry` at the others) -/
def stepsB (e : Nat) : List (Nat × SoftCall) → Comp.Gen TM → Bool
  | [], _ => true
  | (o, s) :: rest, g => match (softEmit o s : CM TM Unit) g with
    | some (_, g') => invB e rest g' && stepsB e rest g'
    | Option.none => false

/-- (track O49f) `Raw.SoftTries`: the entry's loop over `req` gives a cell need -/
def triesB (s : SoftCall) (g : Comp.Gen TM) : Bool :=
  match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
      CM TM (List Pole × List (Nat × Nat × Need))) g with
  | some ((_, tops), _) => !s.req.isEmpty && !(softTriesP tops).isEmpty
  | Option.none => false

/-- (track O49h) THE REGION of `+soft-emit`, entry by entry of `+soft-done`: at every entry `(o, s)`
with tries whose `+soft-free` holds (the tries go after `last`), before the entry, no try register
(`dfn`: the registers of the tried needs, the `def` of `+soft-emit`) is live at the key `o` with the
try registers killed at `last`, in the virtual form of the entries after it (`virtRd`), modulo
`unproxy` (`unpL`): every block's end (`brn` / `clq` tests, jump arguments) counted, which
`+soft-free` does not read.  The pair (such entries, the ones that fail); `none` if an entry crashes -/
def regionW : List (Nat × SoftCall) → Comp.Gen TM → Option (Nat × Nat)
  | [], _ => some (0, 0)
  | (o, s) :: rest, g =>
    let here : Nat × Nat :=
      match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
          CM TM (List Pole × List (Nat × Nat × Need))) g with
      | some ((_, tops), _) =>
        let tries := softTriesP tops
        let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
        if s.req.isEmpty || tries.isEmpty then (0, 0) else
        if softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] != some true then (0, 0) else
        let T := maskOf dfn
        let ok := (liveArrK (mkBlk (unpL { g with blocks := virtRd (rest.map Prod.snd) g.blocks }))
          (fun x => if x == s.last then T else 0)).any fun L => L.getD o 0 &&& T == 0
        (1, if ok then 0 else 1)
      | Option.none => (0, 0)
    match (softEmit o s : CM TM Unit) g with
    | some (_, g') => (regionW rest g').map fun (a, b) => (a + here.1, b + here.2)
    | Option.none => Option.none

/-- (track O49i) THE THREE GAPS of the region (`Raw.SoftGaps`, `lemmas/Ska/DefFirstRunRegion.lean`), entry
by entry of `+soft-done`: at every entry with tries whose `+soft-free` holds, over the labels reached
from the key before `last` (`regL`, the raw blocks): no block end mentions a try register; no head of
a later entry there reads one virtually (its req sources modulo `unproxy`); `unproxy` renames into a
try register only a try register (among the registers the block mentions).  The pair (such entries,
the ones that fail); `none` if an entry crashes -/
def gapsW : List (Nat × SoftCall) → Comp.Gen TM → Option (Nat × Nat)
  | [], _ => some (0, 0)
  | (o, s) :: rest, g =>
    let here : Nat × Nat :=
      match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
          CM TM (List Pole × List (Nat × Nat × Need))) g with
      | some ((_, tops), _) =>
        let tries := softTriesP tops
        let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
        if s.req.isEmpty || tries.isEmpty then (0, 0) else
        if softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] != some true then (0, 0) else
        let u := unproxy g.cond
        let R := regL g.blocks s.last (4 * (TreapMap.tap g.blocks).length + 4) [o] []
        let blk := R.all fun k => match HoonMap.get g.blocks k with
          | some b => (Opt.finRegs b.fin).all (fun z => !dfn.contains z) &&
              (Opt.finRegs b.fin ++ b.body.flatMap Opt.poleRegs).all fun z => !dfn.contains (u z) || dfn.contains z
          | Option.none => true
        let hd := rest.all fun (_, c) => !R.contains c.head || c.req.all fun p => !dfn.contains (u p.1)
        (1, if blk && hd then 0 else 1)
      | Option.none => (0, 0)
    match (softEmit o s : CM TM Unit) g with
    | some (_, g') => (gapsW rest g').map fun (a, b) => (a + here.1, b + here.2)
    | Option.none => Option.none

/-- (track O49j; track O49k: both branches of `+soft-free`) THE FACTS OF THE PROVED CASE of `+soft-emit`
(`Raw.SoftK1Facts` but `sese`, which is in [22]), entry by entry of `+soft-done`: at every entry of kind 1
with tries (`Raw.SoftK1`): labels, jumps and the run's entry `e` below `bo`; no later entry has its head
at `last`; every register of the call's need modulo `unproxy` is live at `last` in the virtual form
(`virtRd`) of the entry and those after it; and when `+soft-free` holds before the entry, the tops'
sources modulo `unproxy` are no try register, nor the registers `+soft-cons` mentions and its answer.
The triple (such entries, the ones that fail, the ones whose `+soft-free` fails); `none` if an entry
crashes -/
def k1W (e : Nat) : List (Nat × SoftCall) → Comp.Gen TM → Option (Nat × Nat × Nat)
  | [], _ => some (0, 0, 0)
  | (o, s) :: rest, g =>
    let here : Nat × Nat × Nat :=
      match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
          CM TM (List Pole × List (Nat × Nat × Need))) g with
      | some ((_, tops), g1) =>
        let tries := softTriesP tops
        let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
        if s.req.isEmpty || tries.isEmpty || s.kin != 1 then (0, 0, 0) else
        let w := softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] == some true
        let u := unproxy g.cond
        let lab := decide (e < g.bo) && (TreapMap.tap g.blocks).all fun (k, b) => decide (k < g.bo) &&
          (Opt.getJmps b.fin).all fun j => decide (j.there < g.bo)
        let hds := rest.all fun (_, c) => c.head != s.last
        let src := tops.all fun t => !dfn.contains (u t.2.1)
        let tom := (tops.map fun (q, r, _) => (q, r)).reverse
        let kon := match (softConsM tom s.ned 1 s.b.less : CM TM (List Pole × Nat)) g1 with
          | some ((kon, rub), _) => (rub :: kon.flatMap Opt.poleRegs).all fun y => !dfn.contains (u y)
          | Option.none => false
        let ned := (liveArr (mkBlk (unpL { g with blocks := virtRd (s :: rest.map Prod.snd) g.blocks }))).any
          fun L => (flattenNeed s.ned).all fun y => (L.getD s.last 0 >>> u y) &&& 1 == 1
        (1, if lab && hds && ned && (!w || (src && kon)) then 0 else 1, if w then 0 else 1)
      | Option.none => (0, 0, 0)
    match (softEmit o s : CM TM Unit) g with
    | some (_, g') => (k1W e rest g').map fun (a, b, c) => (a + here.1, b + here.2.1, c + here.2.2)
    | Option.none => Option.none

/-- (track O49k) THE FACTS KIND 0 NEEDS (toward the step of `+soft-emit` at `%call`, which re-emits
`plain`), entry by entry of `+soft-done`: at every entry of kind 0 with tries, before it: `last` hops
to `plain` with no argument; `plain` is the call `+soft-emit` re-emits, into `pro`, hopping to `out`
with no argument (as `+soft-new`'s caller made it, line 4049); no later entry has its head at `last` or
at `plain`.  The triple (such entries, the ones that fail, the ones whose `+soft-free` fails); `none` if
an entry crashes -/
def k0W : List (Nat × SoftCall) → Comp.Gen TM → Option (Nat × Nat × Nat)
  | [], _ => some (0, 0, 0)
  | (o, s) :: rest, g =>
    let here : Nat × Nat × Nat :=
      match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
          CM TM (List Pole × List (Nat × Nat × Need))) g with
      | some ((_, tops), _) =>
        let tries := softTriesP tops
        let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
        if s.req.isEmpty || tries.isEmpty || s.kin != 0 then (0, 0, 0) else
        let w := softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] == some true
        let lst := match HoonMap.get g.blocks s.last with
          | some b => decide (b.fin = Termin.hop (jmp0 s.plain))
          | Option.none => false
        let pla := decide (HoonMap.get g.blocks s.plain = some ⟨[], [callOpR s.b s.rin Option.none Option.none
          (flattenNeed s.ned) s.pro], Termin.hop (jmp0 s.out)⟩)
        let hds := rest.all fun (_, c) => c.head != s.last && c.head != s.plain
        (1, if lst && pla && hds then 0 else 1, if w then 0 else 1)
      | Option.none => (0, 0, 0)
    match (softEmit o s : CM TM Unit) g with
    | some (_, g') => (k0W rest g').map fun (a, b, c) => (a + here.1, b + here.2.1, c + here.2.2)
    | Option.none => Option.none

/-- (track O49k) the entries of kind `k` with tries, entry by entry of `+soft-done` (`none` if one
crashes) -/
def kindW (k : Nat) : List (Nat × SoftCall) → Comp.Gen TM → Option Nat
  | [], _ => some 0
  | (o, s) :: rest, g =>
    let here : Nat := if s.kin == k && triesB s g then 1 else 0
    match (softEmit o s : CM TM Unit) g with
    | some (_, g') => (kindW k rest g').map (· + here)
    | Option.none => Option.none

/-- The stages of `finishLFCS2` at `pes = ~`: after the run and after `+need-ord-alloc-regs` the
forms (A), (N) with the result's tree; after `+coerce-lazy`, `+soft-done`, the immediates (N) at the
entry; `DefFirst` of the straight. -/
def stages (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (List (Unit → Bool)) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    let e := nex.th.there
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less e nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit TreapMap.tap g3).bind fun g3' =>
        (addOps e (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          let K3 := softK g3.soft
          let R3 := (TreapMap.tap g3.soft).foldl (fun m (_, c) =>
            m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
          let l1 := unpL g1.g
          let D3 := allDefsM (mkBlk (TreapMap.tap (unpM g3.g)))
          let rw : Thunk (Option (Nat × Nat)) := Thunk.mk fun _ => regionW (TreapMap.tap g3.soft) g3.g
          let gw : Thunk (Option (Nat × Nat)) := Thunk.mk fun _ => gapsW (TreapMap.tap g3.soft) g3.g
          let kw : Thunk (Option (Nat × Nat × Nat)) := Thunk.mk fun _ => k1W e (TreapMap.tap g3.soft) g3.g
          let k0 : Thunk (Option (Nat × Nat × Nat)) := Thunk.mk fun _ => k0W (TreapMap.tap g3.soft) g3.g
          some (List.append [fun _ => (gLiveO (softK g1.soft) l1 nex.goal).any fun l => minus l (orphans g1 l1 nex) == 0,
            fun _ => gLiveO (softK g1.soft) l1 nex.goal == some 0,
            fun _ => gLive l1 nex.goal == some 0,
            fun _ => formB 2 g1.g.blocks nex.goal,
            fun _ => (liveArrK (mkBlk (TreapMap.tap (unpM g3.g))) K3).any fun L => (L.getD e 0 &&& (D3 ||| R3)) == 0,
            fun _ => mkBlk (unpL g1.g) == mkBlk (TreapMap.tap (unpM g1.g)),
            fun _ => nB (unpM g3') e, fun _ => nB (unpM g4) e,
            fun _ => nB g3.g.blocks e, fun _ => nB g3'.blocks e, fun _ => nB g4.blocks e,
            fun _ => match finPes env.ring Option.none bak.1 e g4 with
            | some s => let a := mkBlk (TreapMap.tap s.blocks); (Formalization.SkaModel.RawInvRegCheck.defFirstB a (reach a)).getD false
            | Option.none => false,
            -- track O49c: the state facts of `Raw.DFCoEnd` at the run's end
            fun _ => allDefsM (mkBlk l1) >>> g1.g.re == 0,
            fun _ => (TreapMap.tap g1.g.cond).all (fun (k, c) => c.1 == k || (decide (k < g1.g.re) && (treeM nex.laz >>> k) &&& 1 == 0)),
            fun _ => l1.all (fun (k, b) => (Opt.getJmps b.fin).all fun j => match HoonMap.get g1.soft j.there with
              | some c => k == c.head
              | Option.none => true),
            fun _ => (HoonMap.get g1.soft e).isNone,
            -- track O49d: [16] [4] and [17] [0] with the req sources read at the heads
            fun _ => (liveArrK (mkBlk (unpL { g3.g with blocks := srcRd g3.soft g3.g.blocks })) K3).any
              fun L => (L.getD e 0 &&& (D3 ||| R3)) == 0,
            fun _ => (gLiveO (softK g1.soft) (unpL { g1.g with blocks := srcRd g1.soft g1.g.blocks }) nex.goal).any
              fun l => minus l (orphans g1 l1 nex) == 0,
            -- [18] no soft call asks (its failures: the records whose soft map has a req, the cover of [16])
            fun _ => (TreapMap.tap g3.soft).all fun (_, c) => c.req.isEmpty,
            -- track O49e: [19] [16] and [20] [17] in the virtual form (`virtRd`, no soft kills), [19]
            -- also `< re`; [21] `unproxy` keeps every req register at the run's end
            fun _ => (liveArr (mkBlk (unpL { g3.g with blocks := virtRd ((TreapMap.tap g3.soft).map Prod.snd) g3.g.blocks }))).any
              fun L => (L.getD e 0 &&& (D3 ||| R3)) == 0 && L.getD e 0 >>> g3.g.re == 0,
            fun _ => (gLiveO (fun _ => 0) (unpL { g1.g with blocks := virtRd ((TreapMap.tap g1.soft).map Prod.snd) g1.g.blocks }) nex.goal).any
              fun l => minus l (orphans g1 l1 nex) == 0,
            fun _ => let R1 := (TreapMap.tap g1.soft).foldl (fun m (_, c) =>
              m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
            (TreapMap.tap g1.g.cond).all (fun (k, c) => c.1 == k || (R1 >>> k) &&& 1 == 0),
            -- track O49f: [22] `Raw.SoftInv` after every entry of `+soft-done`; [23] no entry has
            -- tries (its failures: the records with tries, the cover of [22] at `DFStages.softTry`)
            fun _ => stepsB e (TreapMap.tap g3.soft) g3.g,
            fun _ => (TreapMap.tap g3.soft).all fun (_, c) => !triesB c g3.g,
            -- track O49g: [24] the structural facts (`sB`, `Raw.DFCoEnd.sese`) at the run's end, [25]
            -- where `+soft-done` starts (after every entry they are in [22])
            fun _ => sB e (TreapMap.tap g1.soft) g1.g.blocks,
            fun _ => sB e (TreapMap.tap g3.soft) g3.g.blocks,
            -- [26] the facts `+coerce-soft` needs where it starts (at `pes = ~` too: they are of `g4`),
            -- `Raw.PesStart` (track O49h: with the entry below `bo`)
            fun _ => let ned := bak.1
            let fl := flattenNeed ned
            let D4 := allDefsM (mkBlk (TreapMap.tap (unpM g4)))
            let N := maskOf fl
            decide (e < g4.bo) && fl.eraseDups.length == fl.length && N >>> g4.re == 0 && N &&& D4 == 0 &&
              fl.all (fun y => unproxy g4.cond y == y) &&
              (TreapMap.tap g4.cond).all (fun (k, c) => decide (k < g4.re) || c.1 == k) &&
              D4 >>> g4.re == 0 &&
              (TreapMap.tap g4.blocks).all (fun (k, b) => decide (k < g4.bo) &&
                (Opt.getJmps b.fin).all fun j => decide (j.there < g4.bo)) &&
              (liveArr (mkBlk (unpL g4))).any fun L => L.getD e 0 >>> g4.re == 0,
            -- track O49h: [27] the region of every entry with tries and `+soft-free` (`regionW`),
            -- [28] no such entry (its failures: the records where [27] checks something)
            fun _ => (rw.get).any (·.2 == 0),
            fun _ => (rw.get).any (·.1 == 0),
            -- track O49i: [29] the three gaps of the region at the same entries (`gapsW`, `Raw.SoftGaps`)
            fun _ => (gw.get).any (·.2 == 0),
            -- track O49j: [30] the facts of the proved case (`k1W`, `Raw.SoftK1Facts`), [31] no such
            -- entry (its failures: the records [30] covers); track O49k: [32] no such entry whose
            -- `+soft-free` fails (its failures: the records with a flag entry of kind 1)
            fun _ => (kw.get).any (·.2.1 == 0),
            fun _ => (kw.get).any (·.1 == 0)]
            -- (a list literal of 33 or more elements elaborates otherwise: append the later stages)
            [fun _ => (kw.get).any (·.2.2 == 0),
            -- track O49k: [33] the facts kind 0 needs (`k0W`), [34] no entry of kind 0 with tries, [35]
            -- no such entry whose `+soft-free` fails, [36] no entry of kind 2 (`%mean`) with tries
            fun _ => (k0.get).any (·.2.1 == 0),
            fun _ => (k0.get).any (·.1 == 0),
            fun _ => (k0.get).any (·.2.2 == 0),
            fun _ => kindW 2 (TreapMap.tap g3.soft) g3.g == some 0,
            -- track O51b: [37] O51 7.2's END BRIDGE from the raw orphan form to `unproxy` (FALSE, see
            -- `DefFirstRunBridgeCheck.lean`): every proper key of
            -- `cond` raw-live at the run's entry (the virtual blocks as they are, the tree's kills) has
            -- an original (`unproxy`) that is an orphan modulo `unproxy`; [38] no proper key of `cond` is
            -- defined in the blocks as they are (so a register undefined raw and fixed by `unproxy` is
            -- undefined modulo `unproxy`)
            fun _ => let u := unproxy g1.g.cond
            (gLiveO (fun _ => 0) (TreapMap.tap (virtRd ((TreapMap.tap g1.soft).map Prod.snd) g1.g.blocks))
              nex.goal).any fun m => (TreapMap.tap g1.g.cond).all fun (k, _) =>
                u k == k || (m >>> k) &&& 1 == 0 || (orphans g1 l1 nex >>> u k) &&& 1 == 1,
            fun _ => let D := allDefsM (mkBlk (TreapMap.tap g1.g.blocks))
            (TreapMap.tap g1.g.cond).all fun (k, _) => unproxy g1.g.cond k == k || (D >>> k) &&& 1 == 0])

/-- the stages (thunks) of every record of a set whose finish returns -/
def finsOf (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    List (List (Unit → Bool)) :=
  rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => stages (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))

/-- per set: records, finishes that return, and per stage of `ks` the records that fail (only the
stages of `ks` are run, so the guard files split the stages between them) -/
def tallyF (ks : List Nat) : List (Nat × Nat × List Nat) :=
  sets.map fun (rs, env, snd) =>
    let xs := finsOf rs env snd
    (rs.length, xs.length, ks.map fun k => (xs.filter fun x => !((x.getD k fun _ => false) ())).length)

def tmOf (l : List (Nat × Blob)) : TM Blob := l.foldl (fun m p => HoonMap.put m p.1 p.2) HoonMap.empty
def ex1 : TM Blob := tmOf [(1, ⟨[5], [], Termin.don 5⟩), (2, ⟨[], [], Termin.hop ⟨[some 5], 1⟩⟩)]
-- block 2 passes `r5`, the parameter of block 1: live at 2 and defined; not live at 1
#guard (nB ex1 1, nB ex1 2, formB 0 ex1 (CGoalL.next (ofSure (lazyReg 5)) (jmp0 2))) = (true, false, true)

end Formalization.SkaModel.Raw.DefFirstRunCheck
