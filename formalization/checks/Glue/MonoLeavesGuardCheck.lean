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

end Formalization.SkaModel.Glue.MonoLeavesGuardCheck

open Formalization.SkaModel.Glue.MonoLeavesGuardCheck
open Formalization.SkaModel.Glue.EntryPathCheck
open Formalization.SkaModel.Raw.DireMapCheck

-- THE CHECK.  `[states, no code, SDW fails, a key split, a key defined, a jump passes ~]`.  NOTHING FAILS.
#guard tally (dmNomms.map lcmAt) == [7, 0, 0, 0, 0, 0]
#guard tally (enumDX.map lcmAt) == [7920, 0, 0, 0, 0, 0]
#guard tabTally tabsR == ([105, 0, 0, 0, 0, 0], [53, 0, 0, 0, 0, 0])
#guard tabTally tabsT == ([241, 0, 0, 0, 0, 0], [18, 0, 0, 0, 0, 0])
