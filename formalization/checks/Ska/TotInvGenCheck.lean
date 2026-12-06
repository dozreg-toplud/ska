import checks.Ska.RawStGenCheck
import checks.Ska.RawInvRegCheck
import checks.Ska.RawInvRegFold
import lemmas.Ska.OptGated

/-! # `TotInv` EXECUTED on the generator states of the registered corpus (track O12, TEST ONLY)

`Compiler.optTotal_of_inv` asks `Opt.TotInv` of the raw straight (`DInvR` without the bracket of the
trace hints): `ParNodup`, `PassOK`, `Acyclic`, `DownPar`, `DefFirst`, `NoLti`, `DefOnceR`.  Track O4
executed it on the 1,076 raw straights of the registered corpus (`RawInvRegCheck.lean`, the clauses
0, 5, 6, 7, 9, 10, 11).  Here it is asked of the GENERATOR, as `RawStGenCheck.lean` (track O5) asks
`RawSt`: at every one of the 483 registered compiles (the three sets of `RawStGenCheck`), of

* the state after the run (`runLCS2` from `%done`) and the state handed to `finPes` (`pes = ~`):
  the clauses that do not name an entry on ALL blocks of the state (`acyclic`, `parNodup`,
  `passOK`, `downPar`, `noLti`), and `defOnce` on all blocks (every register has at most one
  definition site in the whole state: stronger than `DefOnceR`);
* the same blocks with the entry (`nex.th.there`) moved to `0`, as `+to-straight` does before it
  renames the registers (`bs` of `toStraightF`): the seven clauses, `DefFirst` and `DefOnceR` from
  `0`;
* the straight `finPes` returns (the raw straight of the model): the seven clauses.

The twins are those of `RawInvRegCheck.lean` (on the array of the blocks by label).

Result: NOTHING fails at the 483 compiles, on ALL blocks of the states (after the run and at the
end), from `0` and on the straight (track L1, 2026-12-06, the patch `b5b14a3f` of `+crash-need` /
`+soft-emit`, dumps of the patched library).  Before the patch (track O12) `DefFirst` failed at 7
records (3 compiles: `w2` = `k1` = `k20`, `w3` = `k33` = `k38` of the set `soft`, `m6` of the set
`%mean`): a block read a register BEFORE the block that held its only definition, on the
entry-at-`0` blocks and on the straight, which was the compiler's own (`finOkG` = 0 there).
Smallest: `w2` (25 blocks, 3 arguments): block 4 was `%mov 6 4` (`+soft-cut`'s move, added by
`+soft-done` to the soft call's HEAD block) and hopped to block 3 `[%mov 7 3, %imm 5 6]` (the BOND
block), the only definition of `r6`.  The patch puts the `%imm` of `+crash-need`'s soft branch into
the head block, before the move: those 7 records are pinned below and now read nothing early (the
same block counts), and the compiler's straight is still the model's (`finOkG` = 0).  The model's
`+optimize` returns on all three and `ReadsIn` holds there. -/

namespace Formalization.SkaModel.Raw.TotInvGenCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck
open Formalization.SkaModel.Raw.RawStGenCheck (TM)

/-- The states of `RawStGenCheck.states` with the entry label and the straight `finPes` returns
(the text of `finishLFCS2` at `pes = ~`). -/
def statesE (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (Comp.Gen TM × Comp.Gen TM × Nat × Option (Straight TM)) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit Formalization.Compiler.TreapMap.tap g3).bind fun g3' =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          some (g1.g, g4, nex.th.there, finPes env.ring Option.none bak.1 nex.th.there g4)

/-- `defOnce` on every block of `a`: no register has two definition sites. -/
def defOnceAllB (a : RawInvRegCheck.Blk) : Bool := RawInvRegCheck.defOnceRB a (Array.replicate a.size true)

/-- The clauses on ALL blocks: `acyclic`, `parNodup`, `passOK`, `downPar`, `noLti`, `defOnce`. -/
def allB (l : List (Nat × Blob)) : List Bool :=
  let a := RawInvRegCheck.mkBlk l
  [RawInvRegCheck.acyclicB a, RawInvRegCheck.parNodupB a, RawInvRegCheck.passOKB a, RawInvRegCheck.downParB a, RawInvRegCheck.noLtiB a, defOnceAllB a]

/-- The seven clauses of `TotInv` from `0`: `acyclic`, `parNodup`, `passOK`, `downPar`, `defFirst`,
`noLti`, `defOnceR`. -/
def totB (l : List (Nat × Blob)) : List Bool :=
  let a := RawInvRegCheck.mkBlk l
  let R := RawInvRegCheck.reach a
  [RawInvRegCheck.acyclicB a, RawInvRegCheck.parNodupB a, RawInvRegCheck.passOKB a, RawInvRegCheck.downParB a, (RawInvRegCheck.defFirstB a R).getD false, RawInvRegCheck.noLtiB a, RawInvRegCheck.defOnceRB a R]

/-- The blocks with the entry `o` moved to `0` (`bs` of `toStraightF`). -/
def entryAt0 (bl : TM Blob) (o : Nat) : List (Nat × Blob) :=
  match HoonMap.get bl o with
  | Option.none => []
  | some start => Formalization.Compiler.TreapMap.tap (HoonMap.put (HoonMap.del bl o) 0 start)

/-- At a record: `none` when the finish does not return, else `(allB after the run, allB at the
end, totB with the entry at 0 at the end, totB of the straight)`. -/
def atRec (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (List Bool × List Bool × List Bool × List Bool) :=
  match decode r with
  | Option.none => Option.none
  | some d => (statesE (env r d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))).map
      fun (g1, g4, o, s) =>
        (allB (Formalization.Compiler.TreapMap.tap g1.blocks), allB (Formalization.Compiler.TreapMap.tap g4.blocks),
          totB (entryAt0 g4.blocks o),
          match s with
          | some s => totB (Formalization.Compiler.TreapMap.tap s.blocks)
          | Option.none => [])

/-- Per set: records, finishes that return, and per clause the records failing it, for each of the
four lists of `atRec`; and the indices of the failing records per list. -/
def tally (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × List (List Nat) × List (List Nat) :=
  let xs := (rs.zipIdx).filterMap fun (g, i) => (atRec (env g) snd g.d).map (i, ·)
  let pick : Nat → (List Bool × List Bool × List Bool × List Bool) → List Bool := fun k x =>
    match k with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | _ => x.2.2.2
  let lens : List Nat := [6, 6, 7, 7]
  (rs.length, xs.length,
    (lens.zipIdx).map (fun (n, k) => (List.range n).map fun i => (xs.filter fun x => (pick k x.2).getD i true == false).length),
    (lens.zipIdx).map (fun (_, k) => (xs.filter fun x => (pick k x.2).any (· == false)).map (·.1)))

def reg : Nat × Nat × List (List Nat) × List (List Nat) :=
  tally Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd
def soft : Nat × Nat × List (List Nat) × List (List Nat) :=
  tally Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd
def mean : Nat × Nat × List (List Nat) × List (List Nat) :=
  tally Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM

-- THE CHECK, per set: records, finishes that return, failures per clause and the failing records, for
-- (all blocks after the run, all blocks at the end, entry at `0`, the straight).  On ALL blocks of the
-- states nothing fails (`acyclic`, `parNodup`, `passOK`, `downPar`, `noLti`, one definition site per
-- register), and every clause holds from `0` and on the straight on all 483 (track L1: before the
-- patch `b5b14a3f`, `DefFirst`, clause 4 of the last two lists, FAILED on 7 straights: 6 of the `soft`
-- set, records 25 28 70 112 149 161, and 1 of the `%mean` set, record 52; now 0 and 0)
#guard reg = (257, 257, [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]],
  [[], [], [], []])
#guard soft = (171, 171, [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]],
  [[], [], [], []])
#guard mean = (55, 55, [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]],
  [[], [], [], []])

/-- The straight `finPes` returns at record `i` of a set: `(blocks, nargs)`. -/
def strOf (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (i : Nat) :
    Option (List (Nat × Blob) × Nat) :=
  (rs[i]?).bind fun g => match decode g.d with
    | Option.none => Option.none
    | some d => (statesE (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))).bind
        fun (_, _, _, s) => s.map fun s => (Formalization.Compiler.TreapMap.tap s.blocks, s.nargs)

/-- The reads that break `DefFirst`: `(block, register, read by an op)` (the twin `defFirstB` of
`RawInvRegCheck`, listing). -/
def dfBad (l : List (Nat × Blob)) : Option (List (Nat × Nat × Bool)) :=
  let a := RawInvRegCheck.mkBlk l
  let R := RawInvRegCheck.reach a
  let D := RawInvRegCheck.allDefsM a
  (RawInvRegCheck.inGo a ((a.size + 2) * (a.size + 2)) [0] (Array.replicate a.size 0)
    ((Array.replicate a.size false).setIfInBounds 0 true)).map fun I =>
    (RawInvRegCheck.blocks a).flatMap fun (o, b) => if !R.getD o false then [] else
      let ok (cur r : Nat) : Bool := !D.testBit r || cur.testBit r
      let c := b.body.foldl (fun (c : Nat × List (Nat × Nat × Bool)) op =>
        (match Opt.aliasDst op with | some d => c.1 ||| RawInvRegCheck.bit d | none => c.1,
         c.2 ++ ((Opt.aliasReads op).filter (!ok c.1 ·)).map fun r => (o, r, true)))
        (I.getD o 0 ||| RawInvRegCheck.maskOf b.par, [])
      c.2 ++ ((Opt.finRegs b.fin).filter (!ok c.1 ·)).map fun r => (o, r, false)

-- the former failures (track O12): ONE read each, by an op (`%mov src r` of `+soft-cut`): in the
-- 25-block straights (records 25, 70, 112; 3 arguments) block 4 was `%mov 6 4` and hopped to block 3,
-- whose body `[%mov 7 3, %imm 5 6]` was the only definition of `r6`; the 22-block ones (28, 149, 161)
-- read `r14` in block 11; the `%mean` one (record 52, 24 blocks, 3 arguments) `r14` in block 10.  Since
-- the patch (track L1) no read is early there, at the same block counts
#guard ([25, 28, 70, 112, 149, 161].map fun i =>
    (strOf Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
      Formalization.SkaModel.SccLoop.HintSoftCheck.snd i).map fun x => (x.1.length, x.2, dfBad x.1)) ==
  [some (25, 3, some []), some (22, 4, some []), some (25, 3, some []), some (25, 3, some []), some (22, 4, some []),
   some (22, 4, some [])]
#guard (strOf Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
      Formalization.SkaModel.SccLoop.HintSoftCheck.sndM 52).map (fun x => (x.1.length, x.2, dfBad x.1)) ==
  some (24, 3, some [])

/-- At record `i`: the case, `finOkG` (`0`: the blocks of `finishLFCS2` ARE the compiler's dump) and
`dfBad` of those blocks. -/
def dfFin (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (i : Nat) :
    Option (String × Nat × Option (List (Nat × Nat × Bool))) :=
  (rs[i]?).bind fun g => match decode g.d with
    | Option.none => Option.none
    | some d => (finishLFCS2 (S := LS) (Map := Formalization.Compiler.TreapMap Formalization.Hoon.mugF) (env g g.d d)
        snd Formalization.Compiler.TreapMap.tap d.nm d.ord d.cape
        (fun ned => bakeNeed ned (Sock.mk d.cape d.data))).map fun st =>
          (g.d.cs, Formalization.SkaModel.SccLoop.HintRegCheck.finOkG (env g) snd g.d,
           dfBad (Formalization.Compiler.TreapMap.tap st.blocks))

-- THE FINDING WAS THE COMPILER'S (track O12): the same reads in the straight of `finishLFCS2`, which
-- is the compiler's own dump at these records (`finOkG` = 0).  Cases of `tools/hoon/regcorpus.py`:
-- `w2`, `k1`, `k20` (one compile), `w3`, `k33`, `k38`, `m6`: a soft self call
-- `$(i.s .+(i.s), j.s 5, k.s -.j.s)` beneath a dynamic hint.  Since the patch (track L1, dumps of the
-- patched library) the compiler's straight is still the model's and reads nothing early
#guard ([25, 28, 70, 112, 149, 161].map (dfFin Formalization.SkaModel.SccLoop.HintSoftCheck.regs
    Formalization.SkaModel.SccLoop.HintSoftCheck.envG Formalization.SkaModel.SccLoop.HintSoftCheck.snd)) ==
  [some ("w2", 0, some []), some ("w3", 0, some []), some ("k1", 0, some []), some ("k20", 0, some []),
   some ("k33", 0, some []), some ("k38", 0, some [])]
#guard dfFin Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM 52 == some ("m6", 0, some [])

-- and the model's `+optimize` (`OptRingCheck.run`) RETURNS on all three (5, 4, 4 blocks), and plain
-- `ReadsIn` (every read register has a definition somewhere, or is an argument) holds (before the
-- patch, where `DefFirst` failed, it was stronger than totality needed, as O3 found of `TrimBr`)
#guard ([25, 28].map fun i => (strOf Formalization.SkaModel.SccLoop.HintSoftCheck.regs
    Formalization.SkaModel.SccLoop.HintSoftCheck.envG Formalization.SkaModel.SccLoop.HintSoftCheck.snd i).map
    fun x => ((OptRingCheck.run x.2 x.1).map (·.length), RawInvRegCheck.readsInB x.2 (RawInvRegCheck.mkBlk x.1)
      (RawInvRegCheck.reach (RawInvRegCheck.mkBlk x.1)))) == [some (some 5, true), some (some 4, true)]
#guard (strOf Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM 52).map (fun x => ((OptRingCheck.run x.2 x.1).map (·.length),
      RawInvRegCheck.readsInB x.2 (RawInvRegCheck.mkBlk x.1) (RawInvRegCheck.reach (RawInvRegCheck.mkBlk x.1)))) ==
  some (some 4, true)

/-! ## Track O17: `Gated` and `ReadsKept` on code emission's straights

At every one of the 483 compiles, on the straight `finPes` returns (`strOf`): the author's gating rule
`Opt.Gated` (`lemmas/Ska/OptGated.lean`), and `ReadsKept` on the output of the model's structural
loop (`RawInvRegFold.keptInfo`: the walk of the model's `+alias`, the first member as the pick). -/

/-- At record `i`: `(Gated, the walk returns, ReadsKept and the walk drops every fold-dead block of
the loop's output (`Compiler.GatedWalkLive`), may-undefined registers)`. -/
def gatedAt (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (i : Nat) :
    Option (Bool × Bool × Bool × Nat) :=
  (strOf rs env snd i).map fun (l, n) =>
    let k := Formalization.SkaModel.RawInvRegFold.keptInfo (fun l => l.headD 0) n l
    (Opt.gatedB n (⟨l⟩ : Opt.LM Blob), k.1, k.2.1 && k.2.2.2.2.2.all k.2.2.2.2.1.contains,
      (Opt.muOf (⟨l⟩ : Opt.LM Blob)).length)

/-- Per set: straights, the records where `Gated` fails, those where the walk does not return or
`ReadsKept` fails, and the may-undefined registers in all. -/
def gatedTally (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × List Nat × List Nat × Nat :=
  let xs := (List.range rs.length).filterMap fun i => (gatedAt rs env snd i).map (i, ·)
  (xs.length, (xs.filter fun x => !x.2.1).map (·.1), (xs.filter fun x => !(x.2.2.1 && x.2.2.2.1)).map (·.1),
    (xs.map (·.2.2.2.2)).sum)

-- THE CHECK, per set: straights, records where `Gated` fails, records where the walk does not return
-- or `ReadsKept` fails or keeps a fold-dead block, may-undefined registers: `Gated`, `ReadsKept` and
-- `GatedWalkLive` hold on all 483 (9 may-undefined registers, all in the set `soft`)
#guard gatedTally Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd == (257, [], [], 0)
#guard gatedTally Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd == (171, [], [], 9)
#guard gatedTally Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM == (55, [], [], 0)

/-! ## The proxy fact at the end (track O19)

`+to-straight`'s map path renames a parameter `r` to the new name of `unproxy cond r`, and `unproxy`
is not injective; `ParNodup` of the straight needs that no block has two parameters that unproxy to
one register.  Asked at the state handed to `finPes` (`g4`): (a) no parameter of any block is a key
of `cond` (so `unproxy` is the identity on parameters), (b) `unproxy` is injective on every block's
parameters. -/

/-- `List.Nodup` as a Bool. -/
def ndB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && ndB xs

/-- `(a, b)` of the proxy fact at a state. -/
def proxyB (g : Comp.Gen TM) : Bool × Bool :=
  let l := Formalization.Compiler.TreapMap.tap g.blocks
  (l.all fun (_, b) => b.par.all fun r => (HoonMap.get g.cond r).isNone,
   l.all fun (_, b) => ndB (b.par.map (unproxy g.cond)))

/-- Per set: records, finishes that return, records failing (a), records failing (b). -/
def tallyP (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × Nat :=
  let xs := rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => (statesE (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))).map
        fun (_, g4, _, _) => proxyB g4
  (rs.length, xs.length, (xs.filter fun x => !x.1).length, (xs.filter fun x => !x.2).length)

-- THE PROXY FACT, per set: records, finishes that return, failures of (a), failures of (b): NONE fails
#guard (tallyP Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd,
  tallyP Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
  tallyP Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM) = ((257, 257, 0, 0), (171, 171, 0, 0), (55, 55, 0, 0))

end Formalization.SkaModel.Raw.TotInvGenCheck
