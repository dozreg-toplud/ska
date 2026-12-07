import checks.Ska.RawStRunCheck
import checks.Ska.MeanForkCheck

/-! # `SoftEmitAsk`'s two facts as a RUN invariant, executed at every sub-run (track W28j, TEST ONLY)

W28i left `SoftEmitAsk` as two facts of the state where `+soft-done` starts, per `%mean` entry with a
`req`: `MeanParFree` (no block parameter is the ROOT of the entry's need or a source of its `req`) and
`MeanReqFree`.  The candidate run invariant tested here reads the STATE alone (no lazy in flight): per
`%mean` entry with a `req`,
* (bit 4) its root register is in a need of its own `req` (not as the source: `reqRegsC`) or the
  destination of an op of some block (`+split`'s `con` at the bond, `+coerce-lazy`'s `mov`);
* (bit 8) every source of its `req` is the destination of an op (`+crash-need`'s `imm`), a key of
  `cond` (a proxy, `+kern` below the top), or (at the finish) a register of the final need.
With `DefUniq` and the potential `GXD keyDK (reqPot ++ flattenNeed nedFinal)` where `+soft-done`
starts (`du_coerced`), each of these is no parameter: a register is defined at most once, and a
register of `reqPot`, of the final need or a key of `cond` is not defined.  So no clause about the
lazies in flight (W28i 7.2's "no forked lazy has the root of an entry whose key is still in flight")
is needed.  Bits 1, 2 are the two halves of `MeanParFree` themselves, 16 is `MeanReqFree`.

`runC chk` is the text of `runLCS2` with every recursive call wrapped by `WC chk`, which fails
(`none`) when `chk` fails on the state before or after the sub-run: the copy `runW` of
`RawStRunCheck.lean` (`sed`-made) at a check function instead of a mode mask.  The state where
`+soft-done` starts is checked with the final need's registers (`fin`).  Each tally first asks that the
wrapped run returns the jump `runLCS2` returns (a stale copy fails the guard).

**Result**: on `MeanForkCheck`'s witnesses (396 runs, 1188 finishes, 942 `%mean` entries with a `req`
where `+soft-done` starts) and on the registered corpus (483 compiles), the five clauses and `SrcOut`
hold before and after EVERY sub-run and where `+soft-done` starts.  Each disjunct of the root clause
alone fails; the sources are in fact always proxies or final-need registers.  The TREE clause the
goal-stack proof needs (`treeB`: at every entry of the goal's / result's tree whose label is a `%mean`
entry's key, the root is a register of that lazy's sure need or an op's destination) holds too.
`lemmas/Ska/MeanSafeOf.lean` turns the state facts into `SoftEmitAsk` (`softEmitAsk_of_tie`).

Track W28l: the clause `MeanTreeAt` of `Ska/MeanRun.lean` (`treeB` mode 8192: the root at a PURE PATH of
the entry's need, no looks, unless the head is the key, the sure is bunt, an op defines the root or the
entry's own `req` has it) holds at every sub-run and, through the gate `sixB` of `runG`, on the goal's tree
at every `%6` on `%next`, before `+leap` cuts it (the risk W28k 7.4 named; the clause `1024` alone is not
kept by a cut, `8192` is).  About 40 s. -/

namespace Formalization.SkaModel.Raw.MeanRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Lazy

/-- The tree of a goal. -/
def treeG : CGoalL LS → Option (Lazy LS)
  | CGoalL.next laz _ => some laz
  | _ => Option.none

/-- The wrapper: `chk` on the goal's tree and the state before, on the result's tree and the state
after a sub-run. -/
def WC (chk : Option (Lazy LS) → GenSf TM → Bool) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) :
    CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    if !(chk (treeG goal) s) then Option.none else
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') => if !(chk (some nex.laz) s') then Option.none else some (nex, s')

/-- The runner of this file: `RawStRunCheck.runG` at the wrapper `WC chk` and the gate `six` at `%6` on
`%next` (track C9f: one runner; was a copy of `RawStRunCheck.runW`; the gate since track W28l). -/
def runC (chk : Option (Lazy LS) → GenSf TM → Bool) (six : GenSf TM → Lazy LS → Bool) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) : Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS) :=
  RawStRunCheck.runG (WC chk) six env snd

/-! ## The clauses -/

def tapT {ν : Type} (m : TM ν) : List (Nat × ν) := Formalization.Compiler.TreapMap.tap m
def parsT (g : Comp.Gen TM) : List Nat := (tapT g.blocks).flatMap fun (_, b) => b.par
def opsT (g : Comp.Gen TM) : List Nat := (tapT g.blocks).flatMap fun (_, b) => b.body.filterMap Opt.aliasDst
def keysT (g : Comp.Gen TM) : List Nat := (tapT g.cond).map (·.1)
def srcs (c : SoftCall) : List Nat := c.req.map (·.1)
/-- The registers of the needs of `req`, each but its source (`reqRegsC`). -/
def reqR (c : SoftCall) : List Nat := c.req.flatMap fun p => (flattenNeed p.2).filter (· != p.1)

/-- The clauses of `mode` at every `%mean` entry with a `req` (`fin`: the final need's registers at
the finish, `[]` in the run): `1` root no parameter, `2` sources no parameter, `4` root in its own
`req` or an op's destination, `8` sources op destinations, keys of `cond` or in `fin`, `16`
`MeanReqFree`; at every entry: `512` no source of a `req` is a register of its own need (`SrcOut`).
Diagnostics, each one disjunct alone: `32` root in its own `req`, `64` root an op's destination,
`128` sources op destinations, `256` sources keys of `cond` or in `fin`. -/
def chkB (mode : Nat) (fin : List Nat) (s : GenSf TM) : Bool :=
  (mode &&& 512 == 0 || (tapT s.soft).all fun (_, c) => c.req.all fun q => !(flattenNeed q.2).contains q.1) &&
  let es := (tapT s.soft).filter fun (_, c) => c.kin == 2 && !c.req.isEmpty
  if es.isEmpty then true else
  let ps := parsT s.g
  let os := opsT s.g
  let ks := keysT s.g
  es.all fun (_, c) =>
    let R := MeanForkCheck.rootOf c.ned
    (mode &&& 1 == 0 || R.all (!ps.contains ·)) &&
    (mode &&& 2 == 0 || (srcs c).all (!ps.contains ·)) &&
    (mode &&& 4 == 0 || R.all fun r => (reqR c).contains r || os.contains r) &&
    (mode &&& 8 == 0 || (srcs c).all fun r => os.contains r || ks.contains r || fin.contains r) &&
    (mode &&& 16 == 0 || (tapT s.soft).all fun (_, c') => c'.head == c.head ||
      c'.req.all fun p => (flattenNeed p.2).all fun y => !R.contains y && !(srcs c).contains y) &&
    (mode &&& 32 == 0 || R.all fun r => (reqR c).contains r) &&
    (mode &&& 64 == 0 || R.all fun r => os.contains r) &&
    (mode &&& 128 == 0 || (srcs c).all fun r => os.contains r) &&
    (mode &&& 256 == 0 || (srcs c).all fun r => ks.contains r || fin.contains r)

/-- `r` is the root of the need at a pure path (`PRoot` of `Ska/MeanRun.lean`: `fromPath m a` with `m`
rooted at `r`). -/
def rpB (r : Nat) : Need → Bool
  | Need.this x => x == r
  | Need.both x _ _ => x == r
  | Need.pair p Need.none => rpB r p
  | Need.pair Need.none q => rpB r q
  | _ => false

def isBuntS (s : Sure LS) : Bool := (match s.ned with | Need.none => true | _ => false) && (HoonSet.toList s.lok).isEmpty

/-- The tree clauses of `mode` at every entry of the tree (a bond or a fork kid) whose label is a
`%mean` entry's key: `1024` the root of the entry's need is a register of the sure need of the entry's
lazy, or an op's destination, or in the entry's own `req`; `2048` the same without the last; `4096`
(diagnostic, to see the clauses are not vacuous) no such entry at all; `8192` `MeanTreeAt` of
`Ska/MeanRun.lean` (track W28l): the entry's head is its key, or its sure is bunt, or the root is at a
pure path of the sure need with no looks (`PRoot`), an op's destination or in the entry's own `req`. -/
def treeB (mode : Nat) (t : Option (Lazy LS)) (s : GenSf TM) : Bool :=
  if mode &&& 15360 == 0 then true else
  match t with
  | Option.none => true
  | some laz =>
    let os := opsT s.g
    (entries laz).all fun (k, l) => match HoonMap.get s.soft k with
      | some c => c.kin != 2 || ((mode &&& 4096 == 0 && (MeanForkCheck.rootOf c.ned).all fun r =>
          (mode &&& 1024 == 0 || (flattenNeed l.sure.ned).contains r || os.contains r || (reqR c).contains r) &&
          (mode &&& 2048 == 0 || (flattenNeed l.sure.ned).contains r || os.contains r)) &&
          (mode &&& 8192 == 0 || c.head == k || isBuntS l.sure || (MeanForkCheck.rootOf c.ned).all fun r =>
            os.contains r || (reqR c).contains r || (rpB r l.sure.ned && (HoonSet.toList l.sure.lok).isEmpty)))
      | Option.none => true

/-- The gate at `%6` on `%next`: the clause `8192` of `mode` on the goal's tree, before `+leap` cuts it. -/
def sixB (mode : Nat) (s : GenSf TM) (laz : Lazy LS) : Bool := treeB (mode &&& 8192) (some laz) s

/-- The state and tree clauses. -/
def chkT (mode : Nat) (fin : List Nat) (t : Option (Lazy LS)) (s : GenSf TM) : Bool :=
  chkB mode fin s && treeB mode t s

/-- The number of `%mean` entries with a `req` (to see the test is not vacuous). -/
def nReq (s : GenSf TM) : Nat := ((tapT s.soft).filter fun (_, c) => c.kin == 2 && !c.req.isEmpty).length

/-! ## `MeanForkCheck`'s witnesses -/

/-- At a witness: `none` when the run does not return; else whether the wrapped run returns, and per
final need whether the clauses hold where `+soft-done` starts, and the entries with a `req` there. -/
def atWit (mode : Nat) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (Bool × List (Bool × Nat)) :=
  match runLCS2 (S := LS) (Map := TM) MeanForkCheck.envF snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) with
  | Option.none => Option.none
  | some (nex, g1) =>
    let w := WC (chkT mode []) (runC (chkT mode []) (sixB mode) MeanForkCheck.envF snd Option.none nm) CGoalL.done [] (GenSf.ofGen gen0)
    let fins := MeanForkCheck.ords.map fun ord =>
      if nex.th.args ≠ [] then (true, 0) else
      match (needOrdAllocRegs ord : CM TM Need) g1.g with
      | Option.none => (true, 0)
      | some (nedFinal, g2) =>
        match coerceLazyLS nedFinal Cape.no nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf TM) with
        | Option.none => (true, 0)
        | some (_, g3) => if g3.g.drop then (true, 0) else (chkB mode (flattenNeed nedFinal) g3, nReq g3)
    some (w.isSome && (w.map (·.1.th)) == some nex.th, fins)

/-- Runs; wrapped runs that fail; finishes; finishes that fail; `%mean` entries with a `req` there. -/
def tallyWit (mode : Nat) (snd : Nomm → NeedOrd → Bool) : List Nat :=
  let xs := MeanForkCheck.enumF.filterMap (atWit mode snd)
  let fs := xs.flatMap (·.2)
  [xs.length, (xs.filter (!·.1)).length, fs.length, (fs.filter (!·.1)).length, (fs.map (·.2)).sum]

/-- Runs; wrapped runs that fail with the gate alone: the clause `4096` (no `%mean`-keyed entry, head not
its key, not bunt) on the goal's tree at every `%6` on `%next` (to see `8192` there is not vacuous). -/
def tallyWitG (mode : Nat) (snd : Nomm → NeedOrd → Bool) : List Nat :=
  let gate : GenSf TM → Lazy LS → Bool := fun s laz =>
    (entries laz).all fun (k, l) => match HoonMap.get s.soft k with
      | some c => c.kin != 2 || c.head == k || isBuntS l.sure || mode &&& 4096 == 0
      | Option.none => true
  let xs := MeanForkCheck.enumF.filterMap fun nm =>
    match runLCS2 (S := LS) (Map := TM) MeanForkCheck.envF snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some (nex, _) => some ((runC (fun _ _ => true) gate MeanForkCheck.envF snd Option.none nm CGoalL.done []
        (GenSf.ofGen gen0)).map (·.1.th) == some nex.th)
  [xs.length, (xs.filter (!·)).length]

/-! ## The registered corpus -/

/-- At a record: as `atWit`, at the record's final need, cape and `pes = ~`. -/
def atRecC (mode : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some (nex, g1) =>
      let w := WC (chkT mode []) (runC (chkT mode []) (sixB mode) e snd Option.none d.nm) CGoalL.done [] (GenSf.ofGen gen0)
      let fin : Bool × Nat := if nex.th.args ≠ [] then (true, 0) else
        match (needOrdAllocRegs d.ord : CM TM Need) g1.g with
        | Option.none => (true, 0)
        | some (nedFinal, g2) =>
          match coerceLazyLS nedFinal d.cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf TM) with
          | Option.none => (true, 0)
          | some (_, g3) => if g3.g.drop then (true, 0) else (chkB mode (flattenNeed nedFinal) g3, nReq g3)
      some (w.isSome && (w.map (·.1.th)) == some nex.th, fin)

/-- Per set: records, runs that return, wrapped runs that fail, finishes that fail, `%mean` entries
with a `req` where `+soft-done` starts. -/
def tallyC (mode : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    List Nat :=
  let xs := rs.filterMap fun g => atRecC mode (env g) snd g.d
  [rs.length, xs.length, (xs.filter (!·.1)).length, (xs.filter (!·.2.1)).length, (xs.map (·.2.2)).sum]

def allC (mode : Nat) : List (List Nat) :=
  [tallyC mode Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyC mode Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyC mode Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

-- THE CHECK (witnesses): the five clauses, `SrcOut` and the tree clauses (2048 and 8192, below) hold before
-- and after every sub-run and where `+soft-done` starts (396 runs, 1188 finishes, 942 `%mean` entries with a
-- `req` there); 8192 also at every `%6` on `%next`, on the goal's tree before `+leap` (track W28l)
#guard tallyWit 10783 MeanForkCheck.sndS = [396, 0, 1188, 0, 942]
#guard tallyWit 10783 MeanForkCheck.sndN = [396, 0, 1188, 0, 942]
-- each disjunct of clause 4 alone fails (the root asked: 144 / 168 runs, 622 finishes; the root
-- defined by an op: 80 runs, 272 finishes); of clause 8, the sources as op destinations alone fail,
-- as keys of `cond` or final registers alone they hold
#guard tallyWit 32 MeanForkCheck.sndS = [396, 144, 1188, 622, 942]
#guard tallyWit 32 MeanForkCheck.sndN = [396, 168, 1188, 622, 942]
#guard tallyWit 64 MeanForkCheck.sndS = [396, 80, 1188, 272, 942]
#guard tallyWit 128 MeanForkCheck.sndS = [396, 224, 1188, 870, 942]
#guard tallyWit 256 MeanForkCheck.sndS = [396, 0, 1188, 0, 942]
-- THE TREE CLAUSE (for the goal-stack invariant, asked above with mode 10783 = 543 + 2048 + 8192): at every
-- entry of the goal's tree before and of the result's tree after every sub-run whose label is a `%mean`
-- entry's key, the root of the entry's need is a register of that lazy's sure need or an op's
-- destination; such entries are met (4096 fails at some runs)
#guard (tallyWit 4096 MeanForkCheck.sndS).getD 1 0 > 0
-- THE LEAP RISK (track W28l): `+leap` cuts the need of every entry of the goal's tree at the axes both
-- branches pass, and leaves the parts as riders at the same labels; at an entry whose need has the root
-- of a `%mean` entry beside other registers, a cut may leave the root in one part only and the clause
-- `1024` false at the other.  `8192` (the root at a pure path of the need, no looks) is kept by every cut
-- (`Ska/MeanRun.lean`, `mi_leap`) and holds at every `%6` (above); such entries are met there (4096 at the
-- gate alone fails at 256 / 304 runs)
#guard tallyWitG 4096 MeanForkCheck.sndS = [396, 256]
#guard tallyWitG 4096 MeanForkCheck.sndN = [396, 304]
-- THE CHECK (the registered corpus, state and tree clauses): nothing fails (8 `%mean` entries with a
-- `req` where `+soft-done` starts)
#guard allC 10783 = [[257, 257, 0, 0, 5], [171, 171, 0, 0, 0], [55, 55, 0, 0, 3]]

end Formalization.SkaModel.Raw.MeanRunCheck
