import checks.Ska.DireMapCheck
import checks.Ska.RawInvRegCheck
import checks.Glue.GuardCallsCheck
import lemmas.Ska.CompGenAnnot0

/-! # `MonoEntry` at the whole-subject straights of the tables, EXECUTED (track H1, 2026-12-07, TEST ONLY)

`Glue.classLeaves15_of_end` (`Glue/MonoLeaves.lean`) asks, besides `UnaryEnd` at the class (whose
`TotFacts` `DireMapCheck` executes at every key), the named premise `Glue.MonoEntry`: `EntryFacts` of
every whole-subject straight of `Frag0B` and of the hinted class, i.e. the bracket of the trace hints
`∃ K, TrimBr` (for `OptIn`), `ReadsIn` at the argument count, no `~` passed and a cell annotation
(`NoPoison`, `CelAnn`, for the entry `entryOK_ofK`).

Here they are EVALUATED on the straights `DireMapCheck.unaryAt` gives: `finishLUCH (envK ks true
b).noRing (sndT ks) nm` at every key of the tables of the REGISTERED corpus (`TabModelRegCheck`, 105
keys) and of `tabdump.py`'s one-poke tables (`TabModelCheck`, 241 keys), the twins:
`RawInvRegCheck.clauses` (clause 8 `trimBrB`, clause 12 `readsInB`) and `GuardCallsCheck.blocksOKAB`
(`BlocksOKA` at the greatest annotation, which gives `NoPoison` and `CelAnn`:
`noPoison_of_blocksOKA`, `celAnn_of_blocksOKA`).  Tallied on all the straights, on those whose
nomm is in `Frag0B` (`pure`, `shapeOK`) and on those whose nomm has a hint (`noHint` false, the
hinted class's candidates).

RESULT: NOTHING FAILS.  `TrimBr` and `ReadsIn` hold on all 346 straights (20 of `Frag0B`, 71 hinted);
`BlocksOKA` on the 87 registered ones of at most 30 blocks (guard), and in two single runs (comments
at the end) on all 105 registered ones and on the 205 of `tabdump.py`'s with at most 30 blocks. -/

namespace Formalization.SkaModel.Glue.MonoLeavesCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData
open Formalization.SkaModel.Raw.DireMapCheck
open Formalization.Compiler (TreapMap)

/-- `[trimBr, readsIn]` of a whole-subject straight, and `blocksOKA` where it has at most `g` blocks
(`GuardCallsCheck.blocksOKAB` is a fixed point over all blocks and split registers: minutes on the
largest straights). -/
def entryB (g : Nat) (s : Straight TM) : List Bool × Option Bool :=
  let l := TreapMap.tap s.blocks
  let cl := RawInvRegCheck.clauses s.nargs l
  let m : FM Blob := l.foldl (fun m p => HoonMap.put m p.1 p.2) HoonMap.empty
  ([cl.getD 8 false, cl.getD 12 false], if l.length ≤ g then some (GuardCallsCheck.blocksOKAB m) else Option.none)

/-- `(straights, trimBr failures, readsIn failures, straights with the guard evaluated, guard failures)`. -/
def fails (zs : List (Nomm × List Bool × Option Bool)) : List Nat :=
  [zs.length, (zs.filter fun z => z.2.1.getD 0 true == false).length,
    (zs.filter fun z => z.2.1.getD 1 true == false).length, (zs.filter fun z => z.2.2.isSome).length,
    (zs.filter fun z => z.2.2 == some false).length]

/-- Per table list: `(keys, tallies)` on all the answering straights, on `Frag0B`, on the hinted nomms. -/
def entryOf (g : Nat) (tabs : List (List Key)) : Nat × List Nat × List Nat × List Nat :=
  let ks := tabs.flatMap fun ks => ks.map fun k => (k.nm, unaryAt ks k)
  let ys := ks.filterMap fun (nm, s) => s.map fun s => (nm, entryB g s)
  (ks.length, fails ys, fails (ys.filter fun z => z.1.pure && shapeOK z.1), fails (ys.filter fun z => !z.1.noHint))

end Formalization.SkaModel.Glue.MonoLeavesCheck

open Formalization.SkaModel.Glue.MonoLeavesCheck
open Formalization.SkaModel.Raw.DireMapCheck

-- THE CHECK.  `(keys, [straights, trimBr failures, readsIn failures, straights with the guard evaluated,
-- guard failures])` on all the answering straights, on those of `Frag0B`, on the hinted nomms.  NOTHING FAILS.
-- The registered tables, the guard at most 30 blocks (87 of 105).  At 60 blocks (all 105; once, 2026-12-07, the
-- file then took 60 s): `(105, [105, 0, 0, 105, 0], [13, 0, 0, 13, 0], [53, 0, 0, 53, 0])`.
#guard entryOf 30 tabsR == (105, [105, 0, 0, 87, 0], [13, 0, 0, 13, 0], [53, 0, 0, 37, 0])
-- `tabdump.py`'s tables: `TrimBr` and `ReadsIn` on all 241.  The guard at most 30 blocks (once, 2026-12-07, 75 s,
-- too slow for a guard): `(241, [241, 0, 0, 205, 0], [7, 0, 0, 7, 0], [18, 0, 0, 2, 0])`.
#guard entryOf 0 tabsT == (241, [241, 0, 0, 0, 0], [7, 0, 0, 0, 0], [18, 0, 0, 0, 0])
