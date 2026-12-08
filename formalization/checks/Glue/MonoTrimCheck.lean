import checks.Glue.MonoLeavesPoisAnnCheck
import lemmas.Ska.RawInvCLSpec

/-! # `TrimBr` and `ReadsIn` at the hinted whole-subject finish, and their raw run facts, EXECUTED
(track HT1, 2026-12-09, TEST ONLY)

`MonoEntry` (`Glue/MonoLeaves.lean`) asks `EntryFacts` of `finishLUCH env snd nm`; `monoEntry_of`
(`Glue/MonoLeavesGuard.lean`) leaves open its part `hB`: the bracket of the trace hints `∃ K, TrimBr`
and `ReadsIn` at the argument count.  `Glue/MonoTrim.lean` and `Glue/MonoReads.lean` reduce each to
ONE named fact of the raw state the top `+kerf` leaves (`LUFin`: `o` its block, `sub` its register):

* `Glue.RunBrH` (for `TrimBr`): a stack of open frames brackets the trace hints on every block
  reachable from `o`, empty at `o` (`BrFrom`); its twin `brRaw` is `trimBrB` on the raw blocks with `o`
  moved to `0` (nothing jumps to `0` or to `o`);
* `Glue.LiveUndefH` (for `ReadsIn`, with `LUEnd.noDefLive` of `UnaryEnd`, `topLiveH_of`): a register
  live at `o` in the unproxied blocks that no block defines is `sub`; its twin `undefSub`: every register
  a block reachable from `o` reads and no block defines is `sub` (an undefined register is live at `o`
  exactly when a block reachable from `o` reads it).  The column `noDefLive` (`DefFirst` from `o` on
  `unpM g2`, as `UnaryEndCheck.noDefLiveB`) is the other half of `TopLiveH`, U's open field.

`factsAt` runs the text of `finishLUCH` (the run toward `%done` from `gen0`, `+kerf`, `+to-straight`)
and gives `([trimBr, readsIn] of the straight, [brRaw, noDefLive, undefSub] of the raw state, the
frame ops of the raw blocks)`.  Evaluated on

* the table keys of `DireMapCheck.unaryAt` (`finishLUCH (envK ks true b).noRing (sndT ks)`): the
  REGISTERED corpus (105 keys) and `tabdump.py`'s one-poke tables (241 keys);
* the H line's 792 family nomms of `MonoLeavesPoisAnnCheck` (`famA` 384, `famD` 216, `famE` 192:
  nested `%6` under `%7`, `envD`, `+sound` `&`): no hint, so `TrimBr` is vacuous there;
* `famH`: hinted variants of their shape, so that the brackets are exercised: the dynamic hints
  `%spot`, `%mean` (keyed frames), `%hunk`, `%lose` (frames without key), `%slog` (no frame), the static
  `%bout`, the `%mean` form `Nomm.mean` (no constant: `envD` is not pure), around a `%6`, a `%7`, a
  cell, inside a branch, nested, and with a `%6` as the clue.

RESULT: NOTHING FAILS (`tally`: `[nomms, finishes, trimBr, readsIn, raw states, brRaw, noDefLive,
undefSub failures, finishes with a frame op]`; the guards at the end). -/

namespace Formalization.SkaModel.Glue.MonoTrimCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData
open Formalization.SkaModel.Raw.DireMapCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.RawInvRegCheck (mkBlk reach trimBrB readsInB allDefsM defFirstB)
open Formalization.Compiler (TreapMap)

/-- An op `brOp` reads: a keyed push or pop (`traceKey`), or a frame without key (`stopTag`). -/
def frameOp (op : Pole) : Bool :=
  (Opt.traceKey op).isSome || match op with
    | Pole.hdp n _ _ | Pole.hde n _ _ => stopTag n
    | _ => false

/-- The blocks with the one at `o` moved to `0`. -/
def at0 (l : List (Nat × Blob)) (o : Nat) : List (Nat × Blob) :=
  match l.lookup o with
  | some st => (0, st) :: l.filter (·.1 != o)
  | Option.none => []

/-- Every register a block reachable from `0` reads (`readsInB`'s reads) and no block defines is `r`. -/
def undefSubB (l : List (Nat × Blob)) (r : Nat) : Bool :=
  let a := mkBlk l
  let R := reach a
  let D := allDefsM a
  (RawInvRegCheck.blocks a).all fun (x, b) => !R.getD x false ||
    ((b.body.flatMap Opt.aliasReads) ++ Opt.finRegs b.fin).all fun q => D.testBit q || q == r

/-- The text of `finishLUCH` with the facts of the straight and of the raw state after `+kerf`. -/
def factsAt {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] (toL : Map Blob → List (Nat × Blob))
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (List Bool × List Bool × Nat) :=
  (runLCH (S := LS) (Map := Map) env snd true Option.none nm CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).bind fun ((o, sub), g2) =>
      (toStraightF g2.cond g2.blocks (Need.this sub) o).map fun c =>
        let a := mkBlk (toL c.blocks)
        let l2 := toL g2.blocks
        let u := at0 (toL (Raw.unpM g2)) o
        let au := mkBlk u
        ([trimBrB a, readsInB c.nargs a (reach a)],
         [trimBrB (mkBlk (at0 l2 o)), (defFirstB au (reach au)).getD false, undefSubB u sub],
         (l2.map fun p => (p.2.body.filter frameOp).length).sum)

/-- `[nomms, finishes, trimBr, readsIn, raw states, brRaw, noDefLive, undefSub failures, finishes with a
frame op]`. -/
def tally (rs : List (Option (List Bool × List Bool × Nat))) : List Nat :=
  let xs := rs.filterMap id
  let f (i : Nat) (p : List Bool × List Bool × Nat → List Bool) := (xs.filter fun x => (p x).getD i true == false).length
  [rs.length, xs.length, f 0 (·.1), f 1 (·.1), xs.length, f 0 (·.2.1), f 1 (·.2.1), f 2 (·.2.1),
    (xs.filter fun x => 0 < x.2.2).length]

/-- At the table keys (`unaryAt`'s environment and `+sound`). -/
def tabFacts (tabs : List (List Key)) : List (Option (List Bool × List Bool × Nat)) :=
  tabs.flatMap fun ks => ks.map fun k =>
    factsAt (Map := TM) TreapMap.tap (SccLoop.SoftAgreeCheck.envK ks true k.bell).noRing (sndT ks) k.nm

/-- At a family nomm (`envD`, `+sound` `&`, as `strOf`). -/
def famFacts (nm : Nomm) : Option (List Bool × List Bool × Nat) :=
  factsAt (Map := FM) Raw.blocksOf envD (fun _ _ => true) nm

/-- A dynamic hint (`n11d`) of tag `t`, clue `c`. -/
def hd (t : Nat) (c q : Nomm) : Nomm := Nomm.n11d t c q (A 0)

/-- The hinted family: around a `%6`, a `%7`, a cell, inside a branch, nested, a `%6` clue, `%mean`,
the static `%bout`. -/
def famH : List Nomm :=
  [Tag.spot, Tag.mean, Tag.hunk, Tag.lose, HintTag.slog].flatMap fun t =>
  (sixes.take 6).flatMap fun x => (sixes.drop 6).flatMap fun y =>
    [Nomm.n7 (hd t (z 1) x) y, Nomm.n7 x (hd t (z 6) y), hd t (z 2) (Nomm.n7 x y),
     Nomm.n6 (z 2) (hd t (z 6) x) y, Nomm.n7 (hd t (z 1) (hd Tag.spot (z 6) x)) (hd Tag.hunk (z 2) y),
     Nomm.cons (hd t (z 1) x) y, hd t x (Nomm.n7 y (z 3)),
     Nomm.n7 (Nomm.mean (z 6) bellR2 x (A 0) Option.none) (hd t (z 1) y),
     Nomm.n7 (Nomm.n11s HintTag.bout x (A 0)) (hd t (z 6) y)]

end Formalization.SkaModel.Glue.MonoTrimCheck

open Formalization.SkaModel.Glue.MonoTrimCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.Raw.DireMapCheck
open Formalization Formalization.SkaModel Formalization.SkaModel.Comp
open Nock

-- THE CHECKS.  `[nomms, finishes, trimBr, readsIn, raw states, brRaw, noDefLive, undefSub failures,
-- finishes with a frame op]`.  NOTHING FAILS.
-- The registered corpus (105 keys) and `tabdump.py`'s tables (241 keys).
#guard tally (tabFacts tabsR) == [105, 105, 0, 0, 105, 0, 0, 0, 14]
#guard tally (tabFacts tabsT) == [241, 241, 0, 0, 241, 0, 0, 0, 13]
-- The H line's 792 family nomms (no hint: no frame op).
#guard tally (famA.map famFacts) == [384, 384, 0, 0, 384, 0, 0, 0, 0]
#guard tally (famD.map famFacts) == [216, 216, 0, 0, 216, 0, 0, 0, 0]
#guard tally (famE.map famFacts) == [192, 192, 0, 0, 192, 0, 0, 0, 0]
-- The hinted family (1,620 nomms, 1,368 with a frame op; `%slog` and `%bout` alone push none).
#guard tally (famH.map famFacts) == [1620, 1620, 0, 0, 1620, 0, 0, 0, 1368]
-- Not vacuous: `trimBrB` fails on `push A, push B, pop A` and on a join reached at two stacks;
-- `undefSubB` fails on a read of an undefined register other than `sub`.
#guard !Formalization.SkaModel.RawInvRegCheck.trimBrB (Formalization.SkaModel.RawInvRegCheck.mkBlk
  [(0, ⟨[], [Pole.hdp Tag.spot 1 (A 0), Pole.hdp Tag.spot 2 (A 0), Pole.hde Tag.spot 1 (A 0)], Termin.don 1⟩)])
#guard !Formalization.SkaModel.RawInvRegCheck.trimBrB (Formalization.SkaModel.RawInvRegCheck.mkBlk
  [(0, ⟨[], [], Termin.brn 1 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [Pole.hdp Tag.hunk 1 (A 0)], Termin.hop ⟨[], 3⟩⟩),
   (2, ⟨[], [], Termin.hop ⟨[], 3⟩⟩), (3, ⟨[], [], Termin.don 1⟩)])
#guard Formalization.SkaModel.RawInvRegCheck.trimBrB (Formalization.SkaModel.RawInvRegCheck.mkBlk
  [(0, ⟨[], [], Termin.brn 1 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [Pole.hdp Tag.hunk 1 (A 0)], Termin.hop ⟨[], 4⟩⟩),
   (4, ⟨[], [Pole.hde Tag.hunk 1 (A 0)], Termin.hop ⟨[], 3⟩⟩), (2, ⟨[], [], Termin.hop ⟨[], 3⟩⟩), (3, ⟨[], [], Termin.don 1⟩)])
#guard !undefSubB [(0, ⟨[], [Pole.con 1 2 3], Termin.don 3⟩)] 1
#guard undefSubB [(0, ⟨[], [Pole.con 1 1 3], Termin.don 3⟩)] 1
