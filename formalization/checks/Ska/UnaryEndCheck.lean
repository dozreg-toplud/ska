import checks.Ska.DireMapCheck
import checks.Ska.RawStRunCheck

/-! # `LUEnd` at the end of the whole-subject run, EXECUTED (track U1, TEST ONLY)

`Raw.LUEnd g o` (`lemmas/Ska/TotInvUnary.lean`) is the named premise that `Glue.unaryFacts_of` asks
(through `Glue.UnaryEnd`) of the state `g` the whole-subject finish `finishLUCH` hands to
`+to-straight`: `runLCH env snd true` toward `%done` from `gen0`, then `+kerf` (`o` its block).  Its
four fields, as Bools on that state:

* `cnt`: the count over `keyDK` (`GXD (keyDK fun _ => false) g []`), EXACT: at every register defined
  (a parameter or an op's destination, `RawStRunCheck.defsAll`) or a key of `cond`, the definitions,
  the key mark and "at or above `re`" add up to at most one;
* `downPar`: `RawStRunCheck.downParAllB` (all blocks of the state);
* `argNoKey`: no argument of a jump a key of `cond`, EXACT;
* `noDefLive`: the twin of `NoDefLive (unpM g) o`: `RawInvRegCheck.defFirstB` on the blocks renamed by
  `unproxy` with the entry `o` moved to `0` (`TotInvGenCheck.entryAt0`).

EVALUATED at the keys of `DireMapCheck`: the tables of the REGISTERED corpus (105 keys) and of
`tabdump.py`'s 73 one-poke tables (241 keys), at the compiler's environment without rings
(`SoftAgreeCheck.envK .. |>.noRing`) and `+sound` of the table, as `DireMapCheck.unaryAt`.

RESULT: NOTHING FAILS: all four fields hold at the 346 states (105 + 241, every run and `+kerf`
answer; 3,288 + 8,196 blocks).  Not vacuous: `cnt` fails on every state at `re := 0`, `noDefLive` at
the lowest block other than the entry on 345 of 346.  About 5 s.  The guards at the end. -/

namespace Formalization.SkaModel.Raw.UnaryEndCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)
open Formalization.SkaModel.Raw.DireMapCheck (TM tabsR tabsT)

/-- `GXD (keyDK fun _ => false) g []`, exact. -/
def cntB (g : Comp.Gen TM) : Bool :=
  let D := RawStRunCheck.defsAll g
  let K := (TreapMap.tap g.cond).map (·.1)
  (D ++ K).all fun y => D.count y + (if K.contains y then 1 else 0) + (if g.re ≤ y then 1 else 0) ≤ 1

/-- `ArgNoKey g.cond g.blocks`, exact. -/
def argNoKeyB (g : Comp.Gen TM) : Bool :=
  (TreapMap.tap g.blocks).all fun (_, b) => (Opt.getJmps b.fin).all fun j => j.args.all fun a =>
    match a with
    | some r => (HoonMap.get g.cond r).isNone
    | Option.none => true

/-- The twin of `NoDefLive (unpM g) o`: `DefFirst` from the entry, on the renamed blocks. -/
def noDefLiveB (g : Comp.Gen TM) (o : Nat) : Bool :=
  let a := RawInvRegCheck.mkBlk (TotInvGenCheck.entryAt0 (unpM g) o)
  (RawInvRegCheck.defFirstB a (RawInvRegCheck.reach a)).getD false

/-- At a key: `none` when the run or `+kerf` fails, else `[cnt, downPar, argNoKey, noDefLive]` of the
state and its number of blocks. -/
def endAt (ks : List Key) (k : Key) : Option (List Bool × Nat) :=
  let env := (SoftAgreeCheck.envK ks true k.bell).noRing
  (runLCH (S := LS) (Map := TM) env (sndT ks) true Option.none k.nm CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).map fun ((o, _), g) =>
      ([cntB g, RawStRunCheck.downParAllB g, argNoKeyB g, noDefLiveB g o], (TreapMap.tap g.blocks).length)

/-- Per table list: `(keys, states reached, failures per field, blocks in all)`. -/
def endOf (tabs : List (List Key)) : Nat × Nat × List Nat × Nat :=
  let ys := tabs.flatMap fun ks => ks.map (endAt ks)
  let xs := ys.filterMap id
  (ys.length, xs.length, (List.range 4).map (fun i => (xs.filter fun x => x.1.getD i true == false).length),
    (xs.map (·.2)).sum)

/-- Not vacuous: per table list, the states where `cntB` fails at `re := 0` and where `noDefLiveB`
fails at the lowest label that is not the entry. -/
def vacOf (tabs : List (List Key)) : Nat × Nat :=
  let ys : List (Bool × Bool) := tabs.flatMap fun ks => ks.filterMap fun k =>
    let env := (SoftAgreeCheck.envK ks true k.bell).noRing
    (runLCH (S := LS) (Map := TM) env (sndT ks) true Option.none k.nm CGoalL.done [] gen0).bind fun (nex, g1) =>
      (kerf nex g1).map fun ((o, _), g) =>
        let other := ((TreapMap.tap g.blocks).map (·.1)).filter (· != o)
        (!cntB { g with re := 0 }, match other.min? with | some z => !noDefLiveB g z | Option.none => false)
  ((ys.filter (·.1)).length, (ys.filter (·.2)).length)

end Formalization.SkaModel.Raw.UnaryEndCheck

open Formalization.SkaModel.Raw.UnaryEndCheck
open Formalization.SkaModel.Raw.DireMapCheck (tabsR tabsT)

-- THE CHECK.  `(keys, states reached, failures of [cnt, downPar, argNoKey, noDefLive], blocks)`: the
-- registered tables, then `tabdump.py`'s.  NOTHING FAILS.
#guard endOf tabsR == (105, 105, [0, 0, 0, 0], 3288)
#guard endOf tabsT == (241, 241, [0, 0, 0, 0], 8196)
-- Not vacuous: `cnt` fails at `re := 0` on every state, `noDefLive` at a block other than the entry on
-- all but one.
#guard vacOf tabsR == (105, 105)
#guard vacOf tabsT == (241, 240)
