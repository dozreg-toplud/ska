import checks.Glue.MonoLeavesPoisonCheck
import checks.Glue.EntryPathCheck
import checks.Ska.DireMapCheck

/-! # The poison certificate `PoisAnn` at the whole-subject straights, EXECUTED (track H5, 2026-12-08, TEST ONLY)

`MonoEntry`'s `EntryFacts` asks `∃ W, PoisAnn c.blocks W` (`Glue/Entry.lean`, since track H5; it was
`NoPoison`, FALSE where `+sect` threads a proxy: `MonoLeavesPoisonCheck`).  `W o F P` is a set of states
at block entries: the facts `F` the branches of a path told (`%brn` / `%brz` on a register: it holds `0`
or not) and the registers `P` that may hold `~`; it covers the entry, no real read (`poleReads`,
`finReads`: not a `%mov` source, not a jump argument) is of a register of `P`, and it is closed under
every edge the facts allow (`edgeOuts`, `Consistent`), the pass moving facts (`PassFact`) and `~`
(`PassPois`) into the parameters.  A certificate exists iff the LEAST one (the states reached from `(0, no facts, no ~)`)
keeps `~` off every real read: `explore true` below computes it.  `explore false` is the same without
facts, i.e. the PATH-INSENSITIVE clause "a parameter that gets `~` is not read before it is defined
again on any block path" (the clause the H5 brief proposed).

RESULTS (`[nomms, no straight, a ~ in the straight, path-insensitive clause fails, certificate fails,
~ moved on by a %mov or a jump argument]`):
* H4's witness `nm1` (`finishLUCH envD &`): the path-insensitive clause FAILS (blocks 31 and 32 test the
  poisoned parameter 22 of the join 9: `brz 22`, on the block path 38 -> 9 -> 5 -> 18 -> 31, which the
  re-test `brz 4` of the flag `brn 4` of block 39 rules out); the certificate holds (47 states).
* three families of nested `%6` under `%7` in the shape of `nm1` (`famA` 384, `famD` 216, `famE` 192
  nomms): `+sect` threads at 786 of them; the path-insensitive clause fails at ALL 786, the certificate
  at NONE; at all 192 of `famE` the `~` is moved on (a jump argument or a `%mov` copies it), and there
  the facts must ride the jump arguments too (with facts of the parameters dropped, all 192 fail).
* the 346 table keys (`unaryAt`: `finishLUCH (envK ks true b).noRing (sndT ks)`) and the 7,920 `enumDX`
  nomms (`finishLUCH envD &`): no `~` at all (so the certificate is `NoPoison`'s), as the raw-state column
  of `MonoLeavesGuardCheck` says: no nomm of those families threads a key through `+sect`. -/

namespace Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData
open Formalization.SkaModel.Raw.DireMapCheck
open Formalization.Compiler (TreapMap)

/-- Facts: a register holds `0` (`true`) or another value (`false`). -/
abbrev FactsL := List (Nat × Bool)

def getF (F : FactsL) (r : Nat) : Option Bool := (F.find? (·.1 == r)).map (·.2)
def killF (F : FactsL) (r : Nat) : FactsL := F.filter (·.1 != r)
def setF (F : FactsL) (r : Nat) (b : Bool) : FactsL := (r, b) :: killF F r
def normF (F : FactsL) : FactsL := (F.toArray.qsort (fun a b => a.1 < b.1)).toList
def normP (P : List Nat) : List Nat := (P.eraseDups.toArray.qsort (· < ·)).toList

/-- The body: (no real read of a register of `P`, the facts after (`factAt`), the registers that may
hold `~` after (`poisAt`: a `%mov` copies, another write clears)). -/
def bodyWalk (body : List Pole) (F : FactsL) (P : List Nat) : Bool × FactsL × List Nat :=
  body.foldl (fun (ok, F, P) p =>
    let ok := ok && (Path.poleReads (A 1) p).all (fun r => !P.contains r)
    match Opt.aliasDst p with
    | Option.none => (ok, F, P)
    | some d => match p with
      | Pole.mov s _ => (ok, killF F d, if P.contains s then d :: P.erase d else P.erase d)
      | _ => (ok, killF F d, P.erase d)) (true, F, P)

/-- `edgeOuts` with `Consistent` (`sens`), or every edge with no fact. -/
def edges (sens : Bool) (fin : Termin) (F : FactsL) : List (Jmp × Option (Nat × Bool)) :=
  let two (s : Nat) (z o : Jmp) :=
    if !sens then [(z, Option.none), (o, Option.none)] else
    (if getF F s == some false then [] else [(z, some (s, true))]) ++
    (if getF F s == some true then [] else [(o, some (s, false))])
  match fin with
  | Termin.brn s z o => two s z o
  | Termin.brz s z o => two s z o
  | f => (Opt.getJmps f).map fun j => (j, Option.none)

/-- The pass: a parameter gets the fact of its argument (`PassFact`; the parameters of a straight are
distinct), `~` into the parameters (`PassPois`). -/
def passA (par : List Nat) (args : List (Option Nat)) (F : FactsL) (P : List Nat) : FactsL × List Nat :=
  let F0 := F.filter fun (r, _) => !par.contains r
  let P0 := P.filter fun r => !par.contains r
  (F0 ++ (par.zip args).filterMap (fun (q, a) => match a with
      | some r => (getF F r).map fun b => (q, b) | Option.none => Option.none),
    (par.zip args).foldl (fun P' (q, a) => match a with
    | Option.none => q :: P'
    | some r => if P.contains r then q :: P' else P') P0)

/-- The least certificate from `(start, [], [])`: `(states, labels with a real read of a register that may
hold ~, ~ moved on by a %mov or a jump argument)`. -/
def explore (sens : Bool) (bl : List (Nat × Blob)) (start : Nat) : Nat × List Nat × Bool :=
  go (bl.length * 64 + 64) [(start, [], [])] [] [] false
where
  go : Nat → List (Nat × FactsL × List Nat) → List (Nat × FactsL × List Nat) → List Nat → Bool →
      Nat × List Nat × Bool
  | 0, _, seen, bad, mv => (seen.length, 999999 :: bad, mv)
  | _, [], seen, bad, mv => (seen.length, bad.eraseDups, mv)
  | f + 1, (o, F, P) :: rest, seen, bad, mv =>
    if seen.contains (o, F, P) then go f rest seen bad mv else
    let seen := (o, F, P) :: seen
    match bl.lookup o with
    | Option.none => go f rest seen bad mv
    | some b =>
      let (ok, F1, P1) := bodyWalk b.body F P
      let mv := mv || b.body.any (fun p => match p with | Pole.mov s _ => P.contains s | _ => false) ||
        (Opt.getJmps b.fin).any (fun j => j.args.any fun a => match a with | some r => P1.contains r | _ => false)
      let ok := ok && (Path.finReads b.fin).all fun r => !P1.contains r
      let bad := if ok then bad else o :: bad
      let nexts := (edges sens b.fin (if sens then F1 else [])).filterMap fun (j, fact) =>
        match bl.lookup j.there with
        | Option.none => Option.none
        | some bt =>
          let F2 := match fact with | some (s, v) => setF F1 s v | Option.none => F1
          let (F3, P3) := passA bt.par j.args (if sens then F2 else []) P1
          some (j.there, (if sens then normF F3 else []), normP P3)
      go f (nexts ++ rest) seen bad mv

/-- Some jump passes `~`. -/
def poisonL (bl : List (Nat × Blob)) : Bool :=
  bl.any fun (_, b) => (Opt.getJmps b.fin).any fun j => j.args.contains Option.none

/-- `[straights asked, no straight, a ~, path-insensitive fails, certificate fails, ~ moved on]`. -/
def tallyP (rs : List (Option (List (Nat × Blob)))) : List Nat :=
  let qs := rs.filterMap id
  let ps := qs.filter poisonL
  let ex := ps.map fun bl => (explore false bl 0, explore true bl 0)
  [rs.length, rs.countP (·.isNone), ps.length, ex.countP (fun (a, _) => !a.2.1.isEmpty),
   ex.countP (fun (_, b) => !b.2.1.isEmpty), ex.countP (fun (a, _) => a.2.2)]

/-- The whole-subject straight of the hinted run, `envD` and `+sound` `&` (as H4's witness). -/
def strOf (nm : Nomm) : Option (List (Nat × Blob)) :=
  (finishLUCH (S := LS) (Map := FM) envD (fun _ _ => true) nm).map fun c => Raw.blocksOf c.blocks

def six (a b c : Nomm) : Nomm := Nomm.n6 a b c

/-- `[7 [6 a [6 b c d] e] [6 f g h]]` (the shape of `nm1`). -/
def famA : List Nomm :=
  [2, 6].flatMap fun a => [6, 2].flatMap fun b => [14, 7].flatMap fun c => [15, 6].flatMap fun d =>
  [7, 3].flatMap fun e => [2, 6, 3].flatMap fun f => [6, 14].flatMap fun g => [7, 15].map fun h =>
    Nomm.n7 (six (z a) (six (z b) (z c) (z d)) (z e)) (six (z f) (z g) (z h))

def sixes : List Nomm :=
  [2, 6].flatMap fun a => [6, 14, 7].flatMap fun b => [7, 15].map fun c => six (z a) (z b) (z c)

/-- `[7 [6 a x y] [6 g [6 6 14 15] 7]]`, `x`, `y` `%6`s. -/
def famD : List Nomm := (sixes.take 6).flatMap fun x => (sixes.drop 6).flatMap fun y => [2, 6].flatMap fun a =>
  [2, 6, 3].map fun g => Nomm.n7 (six (z a) x y) (six (z g) (six (z 6) (z 14) (z 15)) (z 7))

/-- Three levels: `[7 [6 a [6 b [6 c d 15] 6] 7] [6 h [6 i 6 14] l]]`. -/
def famE : List Nomm := [2, 6].flatMap fun a => [2, 6].flatMap fun b => [2, 6].flatMap fun c => [14, 7].flatMap fun d =>
  [2, 6, 3].flatMap fun h => [6, 2].flatMap fun i => [7, 15].map fun l =>
  Nomm.n7 (six (z a) (six (z b) (six (z c) (z d) (z 15)) (z 6)) (z 7)) (six (z h) (six (z i) (z 6) (z 14)) (z l))

/-- The straights of the table keys (`unaryAt`). -/
def tabStr (tabs : List (List Key)) : List (Option (List (Nat × Blob))) :=
  tabs.flatMap fun ks => ks.map fun k => (unaryAt ks k).map fun s => TreapMap.tap s.blocks

end Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck

open Formalization.SkaModel Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck
open Formalization.SkaModel.Raw.DireMapCheck

-- H4's witness: the path-insensitive clause fails at the two re-tests, the certificate holds.
#guard (strOf nm1).map (fun bl => (poisonL bl, (explore false bl 0).2.1, (explore true bl 0).1,
  (explore true bl 0).2.1)) == some (true, [32, 31], 47, [])
-- `explore` is not vacuous: a real read of a parameter that gets `~` fails both, a re-test saves it.
#guard (explore true [(0, ⟨[], [], Termin.hop ⟨[Option.none], 1⟩⟩), (1, ⟨[5], [], Termin.don 5⟩)] 0).2.1 == [1]
#guard (explore true [(0, ⟨[], [], Termin.brn 3 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.hop ⟨[some 3], 3⟩⟩),
  (2, ⟨[], [], Termin.hop ⟨[Option.none], 3⟩⟩), (3, ⟨[5], [], Termin.brz 3 ⟨[], 4⟩ ⟨[], 5⟩⟩),
  (4, ⟨[], [], Termin.don 5⟩), (5, ⟨[], [], Termin.don 3⟩)] 0).2.1 == []
#guard (explore false [(0, ⟨[], [], Termin.brn 3 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.hop ⟨[some 3], 3⟩⟩),
  (2, ⟨[], [], Termin.hop ⟨[Option.none], 3⟩⟩), (3, ⟨[5], [], Termin.brz 3 ⟨[], 4⟩ ⟨[], 5⟩⟩),
  (4, ⟨[], [], Termin.don 5⟩), (5, ⟨[], [], Termin.don 3⟩)] 0).2.1 == [4]
-- The families of nested `%6`.
#guard tallyP (famA.map strOf) == [384, 0, 384, 384, 0, 0]
#guard tallyP (famD.map strOf) == [216, 0, 210, 210, 0, 0]
#guard tallyP (famE.map strOf) == [192, 0, 192, 192, 0, 192]
-- The table keys (registered, `tabdump.py`'s) and `enumDX`: no `~`.
#guard tallyP (tabStr tabsR) == [105, 0, 0, 0, 0, 0]
#guard tallyP (tabStr tabsT) == [241, 0, 0, 0, 0, 0]
#guard tallyP (Formalization.SkaModel.Glue.EntryPathCheck.enumDX.map strOf) == [7920, 0, 0, 0, 0, 0]
