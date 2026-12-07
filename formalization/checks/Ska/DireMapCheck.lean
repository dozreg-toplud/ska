import checks.Sweep
import checks.Ska.TotInvGenCheck
import checks.Ska.DoneFinCheck
import checks.Ska.SoftAgreeCheck
import checks.Ska.TabModelRegCheck

/-! # The straights of `DireParts` that no corpus check reached, EXECUTED (track T2, TEST ONLY)

`Glue.DireParts` asks `OptTotal` of every straight `+compile-unary` and `+compile-scc` give.  Through
the links of the two gates (`Glue.unaryOut_of_rest`, `Glue.SccFinal.nary` / `FinW`) these are the
straights of three model finishes, and `Compiler.optTotal_of_inv` asks of each `StInv` (a theorem for
all three), the seven clauses of `Opt.TotInv` and `ReadsLoop`:

* the whole-subject finish `finishLUCH env.noRing snd nm` (`+compile-unary`, through `Comp.ringsU`
  at a hint-free nomm and `Comp.ringsH` at a hinted one, then statement (R), `Glue.optTotal_ring`);
* the n-ary soft finish `finishLFCS2 .. pes` at `pes = ~` (`TotInvGenCheck.lean`: the seven clauses
  at the 483 registered compiles; `gatedTally` there: `ReadsKept` with the pick `headD`);
* the same at a PESSIMIZED need (`pes = some`): never executed at the model before (`DoneFinCheck`
  only asks that it answers; `RawInvRegCheck` has the 56 pessimized straights of the compiler's
  caches, class `pess`, as dumps).

Here the seven clauses (`TotInvGenCheck.totB`, from `0`, on the straight) and the twin of
`ReadsLoop` (`RawInvRegFold.keptInfo`, one fuel: the walk returns and `ReadsKept`; the pick is the
head of the list, as `TotInvGenCheck.gatedTally`'s: `ReadsLoop`'s `Ana.pickR FinMap` is not
computable, `FinMap.rap` is noncomputable) are EVALUATED on:

* `unary`: `finishLUCH (envK ks true b).noRing (sndT ks) nm` at every key of the tables of the
  REGISTERED corpus (`TabModelRegCheck`, 20 cases, 105 keys, 54 with a hinted inlined nomm) and of
  `tabdump.py`'s 73 one-poke tables (`TabModelCheck`, 241 keys), the table's own nomm, the
  compiler's environment (`SoftAgreeCheck.envK`) without rings, `+sound` of the table;
* `ring`: the ring model `finishLUCMR (envK ks true b) nm` (the gate's own straight at a hint-free
  key, `Glue.unaryOut_of_rest`) at the hint-free keys of the same tables;
* `nary` / `pess`: `finishLFCS2` at the 501 `%done` runs of `DoneFinCheck` (the four sets of the
  registered corpus, 257 + 171 + 55 + 18), at the `ord` of the collapse, plainly and at every
  pessimized need the final pass can take there (`DoneFinCheck.prevs` where the kept join differs
  from the new need: 909 finishes).

RESULT: NOTHING FAILS.  All eight facts hold on the 346 whole-subject straights (105 registered,
241 of `tabdump.py`; 8,463 blocks), the 275 ring-model straights, the 501 plain and the 909
pessimized n-ary straights (all of them answer; 28,502 blocks).  The guards at the end. -/

namespace Formalization.SkaModel.Raw.DireMapCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

abbrev TM := TreapMap mugF

/-- `[acyclic, parNodup, passOK, downPar, defFirst, noLti, defOnceR]` of the straight (from `0`) and
the twin of `ReadsLoop` (the walk of `+alias` on the structural loop's output returns, `ReadsKept`),
with the number of blocks. -/
def factsB (s : Straight TM) : List Bool × Nat :=
  let l := TreapMap.tap s.blocks
  let k := RawInvRegFold.keptInfo (fun l => l.headD 0) s.nargs l
  (Raw.TotInvGenCheck.totB l ++ [k.1 && k.2.1], l.length)

/-- Per straight list: how many, per fact the number failing, the blocks in all, the straights of
three blocks or more. -/
def tallyF (xs : List (List Bool × Nat)) : Nat × List Nat × Nat × Nat :=
  (xs.length, (List.range 8).map (fun i => (xs.filter fun x => x.1.getD i true == false).length),
    (xs.map (·.2)).sum, (xs.filter fun x => 3 ≤ x.2).length)

/-! ## `+compile-unary`: the whole-subject finish at the table keys -/

/-- The no-ring whole-subject finish at a key (the reference form of `Glue.unaryOut_of_rest`). -/
def unaryAt (ks : List Key) (k : Key) : Option (Straight TM) :=
  finishLUCH (S := LS) (Map := TM) (SoftAgreeCheck.envK ks true k.bell).noRing (sndT ks) k.nm

/-- The ring model at a key (the gate's straight at a hint-free key). -/
def ringAt (ks : List Key) (k : Key) : Option (Straight TM) :=
  finishLUCMR (S := LS) (Map := TM) (SoftAgreeCheck.envK ks true k.bell) k.nm

/-- Per table: `(keys, the finishes that answer)` and the facts of each straight. -/
def unaryOf (tabs : List (List Key)) : Nat × Nat × List (List Bool × Nat) :=
  let ys := tabs.flatMap fun ks => ks.map (unaryAt ks)
  (ys.length, (ys.filter Option.isSome).length, ys.filterMap (·.map factsB))

def ringOf (tabs : List (List Key)) : Nat × Nat × List (List Bool × Nat) :=
  let ys := tabs.flatMap fun ks => (ks.filter (·.nm.noHint)).map (ringAt ks)
  (ys.length, (ys.filter Option.isSome).length, ys.filterMap (·.map factsB))

def tabsR : List (List Key) := TabRegCheck.cs.filterMap decCase
def tabsT : List (List Key) := cases.filterMap decCase

/-! ## `+compile-scc`: the n-ary soft finish, plain and pessimized -/

/-- At a `%done` record: the facts of the straight of `finishLFCS2` at the collapse's `ord`, at
`pes = ~` (first) and at every pessimized need of `prevs` that differs from the new need. -/
def naryOf (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Option (List Bool × Nat) × List (Option (List Bool × Nat))) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some (nex, g1) =>
      match shapeColT nex.laz d.cape with
      | Option.none => Option.none
      | some ord =>
        match needOrdAllocRegs ord g1.g with
        | Option.none => Option.none
        | some (nedF, _) =>
          let new := needToOrd (bakeNeed nedF (Sock.mk d.cape d.data)).1
          let b : Bell := ⟨Sock.mk d.cape d.data, Noun.atom 0⟩
          let fin := fun (pes : Option (Bell × NeedOrd)) =>
            (finishLFCS2 (S := LS) (Map := TM) e snd TreapMap.tap d.nm ord d.cape
              (fun n => bakeNeed n (Sock.mk d.cape d.data)) pes).map factsB
          some (fin Option.none, ((prevs d).filter fun p => msgOrdKept new p d.cape != new).map fun p =>
            fin (some (b, msgOrdKept new p d.cape)))

/-- Per set: `(records, records whose run reaches the finish, plain finishes that answer, the
pessimized finishes tried, those that answer)` and the facts of the plain and of the pessimized
straights. -/
def narySet (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    (Nat × Nat × Nat × Nat × Nat) × List (List Bool × Nat) × List (List Bool × Nat) :=
  let xs := rs.filterMap fun g => naryOf (env g) snd g.d
  let ps := xs.flatMap (·.2)
  ((rs.length, xs.length, (xs.filter (·.1.isSome)).length, ps.length, (ps.filter Option.isSome).length),
    xs.filterMap (·.1), ps.filterMap id)

end Formalization.SkaModel.Raw.DireMapCheck

open Formalization.SkaModel.Raw.DireMapCheck
open Formalization.SkaModel.SccLoop

-- THE CHECK.  Per set: `(straights tried, answering, (straights, failures per fact, blocks in all,
-- straights of three blocks or more))`; facts `[acyclic, parNodup, passOK, downPar, defFirst, noLti,
-- defOnceR, readsLoop]`.  NOTHING FAILS.
-- `+compile-unary`, the no-ring whole-subject finish: the registered tables, then `tabdump.py`'s
#guard (let u := unaryOf tabsR; (u.1, u.2.1, tallyF u.2.2)) == (105, 105, 105, [0, 0, 0, 0, 0, 0, 0, 0], 2264, 105)
-- (on all of `tabsT`, with the ring model below, 52 s: `(241, 241, 241, [0, 0, 0, 0, 0, 0, 0, 0], 6199, 240)` and
-- `(223, 223, 223, [0, 0, 0, 0, 0, 0, 0, 0], 5058, 222)`, in `tools/sweeps/DireMapCheck.lean`, track T5,
-- 2026-12-07, last run: all same; here every 8th table, both models in one guard: `tabsT` is decoded once)
#guard (let t := Formalization.Sweep.stride 8 tabsT; let u := unaryOf t; let v := ringOf t;
  ((u.1, u.2.1, tallyF u.2.2), (v.1, v.2.1, tallyF v.2.2))) ==
  ((32, 32, 32, [0, 0, 0, 0, 0, 0, 0, 0], 1056, 32), (27, 27, 27, [0, 0, 0, 0, 0, 0, 0, 0], 567, 27))
-- the ring model at the hint-free keys
#guard (let u := ringOf tabsR; (u.1, u.2.1, tallyF u.2.2)) == (52, 52, 52, [0, 0, 0, 0, 0, 0, 0, 0], 876, 52)
-- `+compile-scc`'s members at the 501 `%done` runs: `(records, runs reaching the finish, plain finishes
-- answering, pessimized finishes tried, answering)`, then the plain straights, then the pessimized ones
#guard (let n := narySet HintRegCheck.regs HintRegCheck.envG HintRegCheck.snd; (n.1, tallyF n.2.1, tallyF n.2.2)) ==
  ((257, 257, 257, 434, 434), (257, [0, 0, 0, 0, 0, 0, 0, 0], 2716, 227), (434, [0, 0, 0, 0, 0, 0, 0, 0], 8371, 434))
#guard (let n := narySet HintSoftCheck.regs HintSoftCheck.envG HintSoftCheck.snd; (n.1, tallyF n.2.1, tallyF n.2.2)) ==
  ((171, 171, 171, 338, 338), (171, [0, 0, 0, 0, 0, 0, 0, 0], 2888, 169), (338, [0, 0, 0, 0, 0, 0, 0, 0], 8836, 338))
#guard (let n := narySet HintSoftCheck.regsM HintSoftCheck.envM HintSoftCheck.sndM; (n.1, tallyF n.2.1, tallyF n.2.2)) ==
  ((55, 55, 55, 102, 102), (55, [0, 0, 0, 0, 0, 0, 0, 0], 1216, 55), (102, [0, 0, 0, 0, 0, 0, 0, 0], 3152, 102))
#guard (let n := narySet HintSoftCheck.regsO HintSoftCheck.envO HintSoftCheck.sndO; (n.1, tallyF n.2.1, tallyF n.2.2)) ==
  ((18, 18, 18, 35, 35), (18, [0, 0, 0, 0, 0, 0, 0, 0], 328, 18), (35, [0, 0, 0, 0, 0, 0, 0, 0], 995, 35))
