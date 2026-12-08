import checks.Ska.DireMapCheck
import checks.Glue.StraightRenCheck

/-! # The guard's leaves at the two runs, EXECUTED (track H2, 2026-12-08, TEST ONLY)

`Glue/MonoLeavesGuard.lean` reduces the guard of `hK`'s mono side (`GuardMonoC` on `PlainDM`) to
`NskEndC` on `PlainD` at `runLCM env true ~` (no split op splits a key of `cond` at the state the top
`+kerf` leaves; `KeyUndefC` is a theorem there), and the guard part of `MonoEntry` (`NoPoison`, `CelAnn` at
`finishLUCH`) to `TopKerfA` and `NskEndC` at the hinted no-ring run `runLCH env.noRing snd true ~`
(`KeyUndefC` a theorem there).  G's frame target for `NskEndC` is `SDWEndC` (`Glue/NskProxy.lean`:
every split register is defined by an earlier op of its body, or is no key and lies below `re`), which
no check evaluated.  Here, at the state the top `+kerf` leaves, `[states, no code, SDW fails, a key
split, a key defined, a jump passes ~]` (the last: `NoPoison` of the RAW state, which `TopKerfA` needs
through `InvA.ok`; `TopKerfA` itself asks an annotation and is not evaluated):

* at `runLCM envD true ~` (`StraightRenCheck.kerfState`) on the 7 direct calls (`dmNomms`) and the 7,920
  `enumDX` nomms;
* at the hinted no-ring run of the tables' keys (`DireMapCheck.unaryAt`'s run: `(envK ks true b).noRing`,
  `sndT ks`): the REGISTERED corpus (`tabsR`, 105 keys) and `tabdump.py`'s one-poke tables (`tabsT`,
  241 keys), all keys and the hinted ones.

Track H3 adds `TopKerfA` ITSELF (`invAB`: an annotation `K` with `InvA K g` and `FL K bo o` exists iff
the greatest one guards every split), on the same states, with three witnesses that `invAB` is not
vacuous: at `runLCM` (a theorem there, `topKerfA_lcm`) and at the hinted no-ring run (346 keys, 71
hinted, 141 with a `%6`).

RESULT: NOTHING FAILS.  `SDW` holds, no key is split, no key is defined and no jump passes `~` on every
state (the key column is the theorems `keyUndefC_plainD`, `keyUndefC_lch`; at `runLCM` on all of `enumDX`, `PlainD` or
not).  `splitReg` is `EntryCheck.splitReg`, the copy of `Glue.splitReg`. -/

namespace Formalization.SkaModel.Glue.MonoLeavesGuardCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData
open Formalization.SkaModel.Raw.DireMapCheck
open Formalization.Compiler (TreapMap)

/-- `SDW` of a state: every split register is defined by an earlier op of its body, or is no key and
below `re`. -/
def sdwL (bl : List (Nat × Blob)) (key : Nat → Bool) (re : Nat) : Bool :=
  bl.all fun (_, b) => (List.range b.body.length).all fun i =>
    match (b.body[i]?).bind EntryCheck.splitReg with
    | Option.none => true
    | some s => (List.range i).any (fun j => (b.body[j]?.bind Opt.aliasDst) == some s) || (!key s && decide (s < re))

/-- Some split op splits a key (`NskEndC` fails). -/
def keySplitL (bl : List (Nat × Blob)) (key : Nat → Bool) : Bool :=
  bl.any fun (_, b) => (b.body.filterMap EntryCheck.splitReg).any key

/-- Some key has a definition (`KeyUndefC` fails): a parameter or an op's destination. -/
def keyDefL (bl : List (Nat × Blob)) (key : Nat → Bool) : Bool :=
  bl.any fun (_, b) => (b.body.filterMap Opt.aliasDst ++ b.par).any key

/-- Some jump passes `~` (the raw state fails `NoPoison`, so `TopKerfA` fails there: `InvA.ok.noNone`). -/
def poisonL (bl : List (Nat × Blob)) : Bool :=
  bl.any fun (_, b) => (Opt.getJmps b.fin).any fun j => j.args.contains Option.none

/-- `[states, no code, SDW fails, a key split, a key defined, a jump passes ~]`. -/
def tally (rs : List (Option (List (Nat × Blob) × (Nat → Bool) × Nat))) : List Nat :=
  let qs := rs.filterMap id
  [rs.length, rs.countP (·.isNone), qs.countP (fun (bl, k, r) => !sdwL bl k r),
   qs.countP (fun (bl, k, _) => keySplitL bl k), qs.countP (fun (bl, k, _) => keyDefL bl k),
   qs.countP (fun (bl, _, _) => poisonL bl)]

/-- The state at `runLCM envD true ~` (`StraightRenCheck.kerfState`). -/
def lcmAt (nm : Nomm) : Option (List (Nat × Blob) × (Nat → Bool) × Nat) :=
  (StraightRenCheck.kerfState nm).map fun g =>
    (Raw.blocksOf g.blocks, fun x => (HoonMap.get g.cond x).isSome, g.re)

/-- The state at the hinted no-ring run of a key (the run of `unaryAt`). -/
def lchAt (ks : List Key) (k : Key) : Option (List (Nat × Blob) × (Nat → Bool) × Nat) :=
  (runLCH (S := LS) (Map := TM) (SoftAgreeCheck.envK ks true k.bell).noRing (sndT ks) true Option.none k.nm
      CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).map fun (_, g2) =>
      (TreapMap.tap g2.blocks, fun x => (HoonMap.get g2.cond x).isSome, g2.re)

/-- Per table list: the tally on all keys and on the hinted ones. -/
def tabTally (tabs : List (List Key)) : List Nat × List Nat :=
  let ks := tabs.flatMap fun ks => ks.map fun k => (k.nm, lchAt ks k)
  (tally (ks.map (·.2)), tally ((ks.filter fun z => !z.1.noHint).map (·.2)))

/-! ## `TopKerfA` itself: an annotation `K` with `InvA K` and `FL K bo o` (track H3)

`InvA K g` asks `BlocksOKA g.blocks K` (on EVERY block, reachable or not: no jump passes `~`, `K o s`
only off the parameters and off label `0`, every edge into a label with `K` a yes-edge of `%clq s` or
`CellOut K`, every split `%cel`-guarded in its body or under `K` with no earlier write), `drop` off, and
blocks, jumps and `K` below `bo`; `FL K bo o`: no `K` at the start label `o`.  The edge clause is monotone
in `K` and the others are downward closed, so an annotation exists iff the GREATEST one (from every split
register that is no parameter, at every label but `0` and `o`, cut down to the fixed point of the edge
clause, as `EntryPathCheck.kMax` with every label in play) guards every split.  Track H8: `InvA` also asks
`kre` (every annotated register below `re`); the greatest annotation here is drawn from the split registers
of the blocks, which the generator allocates below `re` (not checked here), and `TopKerfA false` is now a
THEOREM on every nomm (`topKerfA_lch_false`, `Glue/GuardCallsSix.lean`). -/

/-- A `%cel s` in the body with no write of `s` after it. -/
def celEndL (b : Blob) (s : Nat) : Bool :=
  (List.range b.body.length).any fun j => b.body[j]? == some (Pole.cel s) &&
    (List.range b.body.length).all fun l => !(j < l) || (b.body[l]?.bind Opt.aliasDst) != some s

/-- One cut of the annotation `K` (indexed by label): keep `s` at `o'` iff every edge into `o'` is a
yes-edge of `%clq s` or `CellOut K` at its source. -/
def kStepA (blA : Array (Option Blob)) (preds : Array (List Nat)) (K : Array (List Nat)) : Array (List Nat) :=
  (List.range K.size).toArray.map fun o' => (K[o']!).filter fun s => (preds[o']!).all fun k =>
    match blA[k]! with
    | Option.none => true
    | some b => (match b.fin with | Termin.clq s' _ w => s' == s && w.there != o' | _ => false) ||
        ((K[k]!).contains s && b.body.all fun q => Opt.aliasDst q != some s) || celEndL b s

def kIterA (blA : Array (Option Blob)) (preds : Array (List Nat)) : Nat → Array (List Nat) → Array (List Nat)
  | 0, K => K
  | f + 1, K => let K' := kStepA blA preds K; if K' == K then K else kIterA blA preds f K'

/-- **An annotation for `TopKerfA nn` exists** at the state with blocks `bl`, start label `st`, `bo` (the
clause "no jump passes `~`" only at `nn = true`, track H6). -/
def invAB (nn : Bool) (bl : List (Nat × Blob)) (st bo : Nat) : Bool :=
  if !(st < bo && (!nn || !poisonL bl) && bl.all (fun (o, b) => o < bo && (Opt.getJmps b.fin).all fun j => j.there < bo))
  then false else
  let U := (bl.flatMap fun (_, b) => b.body.filterMap EntryCheck.splitReg).eraseDups
  let blA : Array (Option Blob) := bl.foldl (fun a (o, b) => a.set! o (some b)) (Array.replicate bo Option.none)
  let preds : Array (List Nat) := bl.foldl (fun a (k, b) =>
    (Opt.getJmps b.fin).foldl (fun a j => a.modify j.there (k :: ·)) a) (Array.replicate bo [])
  let K0 : Array (List Nat) := (List.range bo).toArray.map fun o => match blA[o]! with
    | some b => if o != 0 && o != st then U.filter fun s => !b.par.contains s else []
    | Option.none => []
  let K := kIterA blA preds (bl.length * (U.length + 1) + 1) K0
  bl.all fun (o, b) => (List.range b.body.length).all fun i =>
    match (b.body[i]?).bind EntryCheck.splitReg with
    | Option.none => true
    | some s =>
      ((List.range i).any fun j => b.body[j]? == some (Pole.cel s) &&
        ((List.range i).all fun l => !(j < l) || (b.body[l]?.bind Opt.aliasDst) != some s)) ||
      ((K[o]!).contains s && (List.range i).all fun l => (b.body[l]?.bind Opt.aliasDst) != some s)

/-- The state at the hinted no-ring run of a key, with the start label and `bo`. -/
def lchAtA (ks : List Key) (k : Key) : Option (List (Nat × Blob) × Nat × Nat) :=
  (runLCH (S := LS) (Map := TM) (SoftAgreeCheck.envK ks true k.bell).noRing (sndT ks) true Option.none k.nm
      CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).map fun ((o, _), g2) => (TreapMap.tap g2.blocks, o, g2.bo)

/-- The state at `runLCM envD true ~`, with the start label and `bo` (a THEOREM there on `NoSixC`). -/
def lcmAtA (nm : Nomm) : Option (List (Nat × Blob) × Nat × Nat) :=
  (runLCM (S := LS) (Map := FM) envD true Option.none nm CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).map fun ((o, _), g2) => (Raw.blocksOf g2.blocks, o, g2.bo)

/-- `[states, no code, no annotation]`. -/
def tallyA (nn : Bool) (rs : List (Option (List (Nat × Blob) × Nat × Nat))) : List Nat :=
  [rs.length, rs.countP (·.isNone), (rs.filterMap id).countP fun (bl, st, bo) => !invAB nn bl st bo]

/-- Per table list: `tallyA` on all keys, on the hinted ones, on those with a `%6`. -/
def tabTallyA (tabs : List (List Key)) : List Nat × List Nat × List Nat :=
  let ks := tabs.flatMap fun ks => ks.map fun k => (k.nm, lchAtA ks k)
  (tallyA true (ks.map (·.2)), tallyA true ((ks.filter fun z => !z.1.noHint).map (·.2)),
    tallyA true ((ks.filter fun z => !Comp.noSix z.1).map (·.2)))

-- `invAB` is not vacuous: an unguarded split at the start label, a split behind a plain hop from a block
-- that writes the register, fail; the same split behind the yes-edge of `%clq` passes.
#guard !invAB true [(0, ⟨[], [Pole.hed 5 6], Termin.don 6⟩)] 0 1
#guard !invAB true [(0, ⟨[], [Pole.mov 7 5], Termin.hop ⟨[], 1⟩⟩), (1, ⟨[], [Pole.hed 5 6], Termin.don 6⟩)] 0 2
#guard invAB true [(0, ⟨[], [], Termin.clq 5 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [Pole.hed 5 6], Termin.don 6⟩),
  (2, ⟨[], [], Termin.bom Option.none⟩)] 0 3

end Formalization.SkaModel.Glue.MonoLeavesGuardCheck

open Formalization.SkaModel.Glue.MonoLeavesGuardCheck
open Formalization.SkaModel.Glue.EntryPathCheck
open Formalization.SkaModel.Raw.DireMapCheck

-- THE CHECK.  `[states, no code, SDW fails, a key split, a key defined, a jump passes ~]`.  NOTHING FAILS.
#guard tally (dmNomms.map lcmAt) == [7, 0, 0, 0, 0, 0]
#guard tally (enumDX.map lcmAt) == [7920, 0, 0, 0, 0, 0]
#guard tabTally tabsR == ([105, 0, 0, 0, 0, 0], [53, 0, 0, 0, 0, 0])
#guard tabTally tabsT == ([241, 0, 0, 0, 0, 0], [18, 0, 0, 0, 0, 0])

-- TopKerfA (track H3): `[states, no code, no annotation]`.  AN ANNOTATION EXISTS EVERYWHERE: at `runLCM`
-- (a theorem there, `topKerfA_lcm`: the sanity check of `invAB`) and at the hinted no-ring run of the 346
-- table keys (71 hinted, 141 with a `%6`).
#guard tallyA true (dmNomms.map lcmAtA) == [7, 0, 0]
#guard tallyA true (enumDX.map lcmAtA) == [7920, 0, 0]
#guard tabTallyA tabsR == ([105, 0, 0], [53, 0, 0], [39, 0, 0])
#guard tabTallyA tabsT == ([241, 0, 0], [18, 0, 0], [102, 0, 0])
