import checks.Ska.DefFirstRunCheck
import checks.Ska.RawStRunCheck
import checks.Ska.MeanForkCheck

/-! # The goal-stack family `DF` of `DFRunEnd`, EXECUTED at every sub-run (track O51, TEST ONLY)

`Raw.DFRunEnd` (`Ska/DefFirstRun.lean`) asks `DFCoEnd` after the top run: the orphan form (every register
live at the answer's target, in the virtual blocks read modulo `unproxy`, each entry of its tree defining
its sure need first, is an orphan) and five state facts.  The run calculus asks an invariant at EVERY
state of the run, over the goal stack.  Here the candidate clauses are asked of the running goal before
and of the answer after EVERY sub-run of `runLCS2` (`RawStRunCheck.runG`, the one runner, with the wrapper
`WD`; the riders and the pending elements are not visible to a wrapper), as ABSOLUTE forms (no reference
to the sub-run's start), at the goal `G` and state `s`:
* `1` (O) the orphan form at `G`: in the virtual blocks (`virtRd`) read modulo `unproxy`, every register
  live at `G`'s targets with `G`'s tree's kills (`gLiveO`) is below `re`, undefined, of no node of `G`'s
  tree and of no req need (`orphansG`); `2` the same with the soft kills in place of the virtual ops;
* `4` `defLt`; `8` `unp` (a key of `cond` is below `re`, of no node of `G`'s tree, of no req need);
* `16` `into`; `32` `ent` (no target of `G` is a soft key); `64` `sese` (`sB` at every target of `G`).
(O) at the top run's answer is `DFCoEnd.orphan` (`DefFirstRunCheck` [20]); it implies (LCO) at every
sub-run (live after ⊆ orphans after), so it is the composing form wherever it holds at the start.
`128` (O) RAW: in the virtual blocks as they are (no `unproxy`), every register live at `G`'s targets with
  `G`'s tree's kills is below `re`, undefined (raw), of no node of `G`'s tree, of no req need.

**Results** (full sweeps, scratch, 2026-12-07; the guards below take every 4th / 8th record):
* the state part, mode `124` (`Raw.DFSt` at the running goal): NOTHING FAILS, at the 501 registered
  compiles (257 / 171 / 55 / 18) and at the 396 runs of `MeanForkCheck`'s witnesses;
* the RAW orphan form, mode `128`: NOTHING FAILS, at the 501 and at the 396;
* the orphan form modulo `unproxy`, mode `1` (and `2`, the soft-kill form): FAILS at 11 of the 501
  (9 / 171, 2 / 55), never at the witnesses.  The smallest (517 nodes of nomm, set 2): at the START of
  the run of a `%6` branch (goal `%next` at `11`, tree with no root register), register `14` is live at
  `11`: `11` hops to the join `13`, whence `.. 5 -> 3 -> 22 -> 15` reads the proxy `15` (`cond`: `15 ↦ 14`),
  and `14` is the product of the `%cal` at `25`, in the OTHER branch (`25 -> 24 -> 12 -> 13`), run
  first.  Raw, `15` is undefined (an orphan); modulo `unproxy` it is `14`, defined.  `+sect` (after both
  branches) re-reads such proxies through the join's parameters, so at the top run's end the form
  holds (`DefFirstRunCheck` [20]).  So (O) modulo `unproxy` is not an invariant of the run, and (LCO)'s
  composition "an orphan stays one" fails at the same place (`14` was an orphan where the `%6` run
  started, and the other branch defines it). -/

namespace Formalization.SkaModel.Raw.DFEndCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.GoalRegCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.DefFirstRunCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk blocks bit maskOf allDefsM reach)
open Formalization.Compiler (TreapMap)
open Lazy

/-- the tree of a goal (`bunt` at `%pick` / `%done`) -/
def treeOf : CGoalL LS → Lazy LS
  | CGoalL.next laz _ => laz
  | _ => ofSure Sure.bunt

/-- the targets of a goal -/
def tgts : CGoalL LS → List Nat
  | CGoalL.next _ th => [th.there]
  | CGoalL.pick y n => [y.there, n.there]
  | CGoalL.done => []

/-- the registers of every req need of the soft map -/
def reqM (s : GenSf TM) : Nat :=
  (TreapMap.tap s.soft).foldl (fun m (_, c) => m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0

/-- the orphans of `s` (blocks modulo `unproxy` `l`) at the tree `laz`: below `re`, no definition, of no
node of `laz`, of no req need (`orphans` at a tree) -/
def orphansG (s : GenSf TM) (l : List (Nat × Blob)) (laz : Lazy LS) : Nat :=
  minus (minus (minus ((1 <<< s.g.re) - 1) (allDefsM (mkBlk l))) (treeM laz)) (reqM s)

/-- the clauses of `mode` at the goal `G` and the state `s` -/
def dfB (mode : Nat) (G : CGoalL LS) (s : GenSf TM) : Bool :=
  let l := unpL s.g
  let laz := treeOf G
  (mode &&& 1 == 0 ||
    (gLiveO (fun _ => 0) (unpL { s.g with blocks := virtRd ((TreapMap.tap s.soft).map Prod.snd) s.g.blocks }) G).any
      fun m => minus m (orphansG s l laz) == 0) &&
  (mode &&& 2 == 0 || (gLiveO (softK s.soft) l G).any fun m => minus m (orphansG s l laz) == 0) &&
  (mode &&& 128 == 0 ||
    (gLiveO (fun _ => 0) (TreapMap.tap (virtRd ((TreapMap.tap s.soft).map Prod.snd) s.g.blocks)) G).any
      fun m => minus m (orphansG s (TreapMap.tap s.g.blocks) laz) == 0) &&
  (mode &&& 4 == 0 || allDefsM (mkBlk l) >>> s.g.re == 0) &&
  (mode &&& 8 == 0 || (TreapMap.tap s.g.cond).all fun (k, c) =>
    c.1 == k || (decide (k < s.g.re) && (treeM laz >>> k) &&& 1 == 0 && (reqM s >>> k) &&& 1 == 0)) &&
  (mode &&& 16 == 0 || l.all fun (k, b) => (Opt.getJmps b.fin).all fun j => match HoonMap.get s.soft j.there with
    | some c => k == c.head
    | Option.none => true) &&
  (mode &&& 32 == 0 || (tgts G).all fun t => (HoonMap.get s.soft t).isNone) &&
  (mode &&& 64 == 0 || (tgts G).all fun t => sB t (TreapMap.tap s.soft) s.g.blocks)

/-- The wrapper: `chk` on the goal and the state before, on the answer's goal and the state after a sub-run. -/
def WD (chk : CGoalL LS → GenSf TM → Bool) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) :
    CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    if !(chk goal s) then Option.none else
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') => if !(chk nex.goal s') then Option.none else some (nex, s')

/-- the wrapped run: `RawStRunCheck.runG` at `WD (dfB mode)`, the top run wrapped too -/
def runD (mode : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (NextL LS × GenSf TM) :=
  WD (dfB mode) (RawStRunCheck.runG (WD (dfB mode)) (fun _ _ => true) env snd Option.none nm) CGoalL.done []
    (GenSf.ofGen gen0)

/-- at a compile: `none` when `runLCS2` does not return; else whether the wrapped run returns its jump,
and the size of the formula -/
def atNm (mode : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (Bool × Nat) :=
  match runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) with
  | Option.none => Option.none
  | some (nex, _) => some (((runD mode env snd nm).map (·.1.th)) == some nex.th, RawStRunCheck.nsz nm.toNoun)

/-- per set of the registered corpus (every `k`-th record): records, runs that return, wrapped runs
that fail, the three smallest failing sizes -/
def tallyR (k mode : Nat) : List (Nat × Nat × Nat × List Nat) :=
  sets.map fun (rs, env, snd) =>
    let rs := Sweep.stride k rs
    let xs := rs.filterMap fun g => match decode g.d with
      | some d => atNm mode (env g g.d d) snd d.nm
      | Option.none => Option.none
    let bad := xs.filter fun x => !x.1
    (rs.length, xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

/-- the hand witnesses of `MeanForkCheck` (`%mean` with forks and req; every `k`-th), at `snd`: runs that
return, wrapped runs that fail, the three smallest failing sizes -/
def tallyH (k mode : Nat) (snd : Nomm → NeedOrd → Bool) : Nat × Nat × List Nat :=
  let xs := (Sweep.stride k MeanForkCheck.enumF).filterMap (atNm mode MeanForkCheck.envF snd)
  let bad := xs.filter fun x => !x.1
  (xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

/-! ## The guards (each set every `k`-th record; the full sweeps are quoted in the header) -/

-- the wrapper computes what `runLCS2` computes
#guard tallyR 8 0 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, []), (3, 3, 0, [])]
-- THE STATE PART (`Raw.DFSt`, 124) and THE RAW ORPHAN FORM (128) at every sub-run: nothing fails
#guard tallyR 4 252 = [(65, 65, 0, []), (43, 43, 0, []), (14, 14, 0, []), (5, 5, 0, [])]
#guard tallyH 4 252 MeanForkCheck.sndS = (99, 0, [])
-- THE FINDING: the orphan form modulo `unproxy` (1) fails at a `%6` branch's start (smallest: 517)
#guard tallyR 8 1 = [(33, 33, 0, []), (22, 22, 3, [517, 549, 1307]), (7, 7, 0, []), (3, 3, 0, [])]

end Formalization.SkaModel.Raw.DFEndCheck
