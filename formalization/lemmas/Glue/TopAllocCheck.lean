import lemmas.Ska.SccLoopHintCheck
import lemmas.Compiler.CompSetTreap

/-! # `hA` at a MISS callee: `OrdAlloc` of the MODEL need (track X6, 2026-12-04, TEST ONLY)

`hA : CalleeNeedsAlloc (UnaryRunAt ArP)` (`Glue/Answers17.lean`) asks, with K's gate record as a
PREMISE, `Comp.OrdAlloc nb` at every need `nb` the record's environment gives a callee of the key.
At a callee that is a MISS (alone in its SCC, no self call: the disjunct `OneCalleeS` of the
record's `table`, `Compiler/CompSccOfSoft.lean`) the need is pinned only by the record:
`env.need b = some st.need` where `st` is the MODEL's final pass `finishLFCS2 envb snd .. nm ord
cape (bakeNeed · less.b)` at an `envb`, a `snd` and a `fuel` the record CHOOSES (`ord` is
`shapeCol fuel` of the run `runLCS2 envb snd ..`, and `needOrdAllocRegs ord` returns).  The pill
ties `envb` to the compiler only under `CCBelowD` (in `OneRunS`), so the claim is about the model
at every such choice; `tools/hoon/ordalloc.hoon` tests the needs of the COMPILER's caches only.

Here the claim is evaluated at the 33 one-bell compiles with no self call of the dumped corpus
`sccreal.py --hint` (`HintData.recs`, `oneNoSelf`; `Ska/SccLoopHintCheck.lean`), the sets folded
in the pill's order (`S := TSet`, `Compiler/CompSetTreap.lean`), at the compiler's environment
(`envT`, `sndT`) and at eight others (the record may choose any): `snd` constant `&` and `|`, every
callee need `[%this ~]`, `[%none ~]` and absent, every sure need `[%this ~]`, no ring, `sof`
constant `&`.  Per environment: the compiles where every step of `OneCalleeS` answers (the run, the
shape at fuel 64, no argument left, `needOrdAllocRegs`, the final pass), and of those the ones
whose need `st.need` fails `OrdAlloc` (`ordAllocB`, the two `?<` of `+need-ord-alloc-regs`).
Result: none fails at any of the nine (the guards below); all nine answer at the 33, except
the one with every callee need absent (7: the run of the other 26 reads a callee's need).  The need is `+bake-need` of a need that
passed the asserts, and `+bake-need`'s `consOrdB` never makes a pair of two `[%none ~]`. -/

namespace Formalization.SkaModel.SccLoop.TopAllocCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.HintCheck
open Formalization.Compiler (TSet)

/-- `Comp.OrdAlloc` as a test: no pair and no `%both` of two `[%none ~]`, at every node. -/
def ordAllocB : NeedOrd → Bool
  | NeedOrd.none => true
  | NeedOrd.this => true
  | NeedOrd.pair p q => ordAllocB p && ordAllocB q && !(p == NeedOrd.none && q == NeedOrd.none)
  | NeedOrd.both p q => ordAllocB p && ordAllocB q && !(p == NeedOrd.none && q == NeedOrd.none)

/-- The need `st.need` of `OneCalleeS` at the environment `e` and `+sound` `snd` (fuel 64):
`none` where a step fails, else `some (ord, need)`. -/
def modelNeed (e : CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Option (NeedOrd × NeedOrd) :=
  match decode r with
  | none => none
  | some d =>
    match runLCS2 (S := TSet) (Map := FM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | none => none
    | some (nex, g1) =>
      if !nex.th.args.isEmpty then none else
      match shapeCol 64 nex.laz d.cape with
      | none => none
      | some ord =>
        match needOrdAllocRegs ord g1.g with
        | none => none
        | some _ =>
          (finishLFCS2 (S := TSet) (Map := FM) e snd tapFM d.nm ord d.cape
            (fun n => bakeNeed n (Sock.mk d.cape d.data))).map fun st => (ord, st.need)

/-- The environments: the compiler's, and eight others a record may choose. -/
def envs (r : DoneRec) (d : Dec) : List (CallEnv × (Nomm → NeedOrd → Bool)) :=
  let e := HintCheck.envT r d
  [(e, sndT), (e, fun _ _ => true), (e, fun _ _ => false),
   ({ e with need := fun _ => some NeedOrd.this }, sndT),
   ({ e with need := fun _ => some NeedOrd.none }, sndT),
   ({ e with need := fun _ => Option.none }, sndT),
   ({ e with sure := fun _ => NeedOrd.this }, sndT),
   ({ e with ring := fun _ => Option.none }, sndT),
   ({ e with sof := fun _ _ _ _ _ => true }, sndT)]

/-- Per environment `[answers, ord fails, need fails]` at one compile (`0`/`1`). -/
def row (r : DoneRec) : List (List Nat) :=
  match decode r with
  | none => []
  | some d => (envs r d).map fun (e, snd) =>
    match modelNeed e snd r with
    | none => [0, 0, 0]
    | some (o, n) => [1, if ordAllocB o then 0 else 1, if ordAllocB n then 0 else 1]

/-- The one-bell compiles with no self call. -/
def ones : List DoneRec := HintData.recs.filter oneNoSelf

def sum3 (l : List (List Nat)) : List Nat :=
  l.foldl (fun a x => (a.zip x).map fun (p, q) => p + q) [0, 0, 0]

/-- The totals per environment over the 33 compiles. -/
def totals : List (List Nat) :=
  (List.range 9).map fun i => sum3 (ones.map fun r => (row r).getD i [0, 0, 0])

#guard ones.length = 33
-- at the compiler's environment the model gives the compiler's need (`finOkH` is `0` at all 47)
-- and the need passes `OrdAlloc` (the compiler asserted it)
#guard ones.all fun r => finOkH sndT r == 0
-- THE CHECK: no environment gives a need, or a shape, that fails `OrdAlloc`
#guard totals.all fun t => t.drop 1 == [0, 0]
-- the environments are not idle: how many of the 33 answer at each
-- (with every callee need absent the run answers at 7: the other 26 read a callee's need)
#guard totals.map (·.head!) = [33, 33, 33, 33, 33, 7, 33, 33, 33]

end Formalization.SkaModel.SccLoop.TopAllocCheck
