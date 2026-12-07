import checks.Ska.DownParCondCheck
import checks.Ska.DownParSoftCheck

/-! # `+soft-emit`'s step of `DPV`, EXECUTED at every soft call (track C4, TEST ONLY)

`SoftDoneDP` (`Ska/DownParVFin.lean`) asks `DownPar` after `+soft-done` from `DPV` with the soft map's
virtual parameters (`softV`) where it starts.  `+soft-done` is `+soft-emit` of each soft call in turn;
each re-ends old blocks (`head`, `last`, `plain`, `epil`) and adds new ones, so the step lemma is
`Raw.downParV_agree` (`Ska/DownParVHop.lean`) with `E` the labels whose block changed.  Here, on the
registered corpus (the three sets of `RawStGenCheck`: 257, 171, 55), along `finishLFCS2` at `pes = ~`,
at every `+soft-emit` of a call with a `req` (from `g` to `g'`, `V` the `softV` of the soft map where
`+soft-done` starts, NO op destinations), per call:
* `eA`: every jump with arguments of a block at `E` is safe in `g'` (`downParV_agree`'s `hA`);
* `eB`: every jump with arguments of a block off `E` that reaches (in `g`) a label of `E` is safe at
  what `g'` reaches from that label (`hB`);
* `kE`: the old labels of `E` are among `head`, `last`, `plain` and `epil`;
* `hl`: `head` reaches `last` in `g`; `lp`: `last` reaches `plain`; `lo`: `last` reaches `out`;
* `oo`: the `out` region of `g` reaches none of `head`, `last`, `plain`;
* `dp`: `DPV` of `g'` with `V` (the conclusion, per call).

**Result** (the guards): at 35 / 76 / 34 calls with a `req` (`%call` 3 / 32 / 23, `%tail` 27 / 44 / 8,
`%mean` 5 / 0 / 3) every fact holds, but `lo` at the tails (no `out`).  So the step of `+soft-emit` adds
no reach between old labels: each re-ended block's new exits (`ht`, `lt`, `out` through the new
merge or join) are reached from it already (`hl`, `lp`, `lo`, `plain` hops to `out`), the `out` region
does not come back (`oo`), and the new blocks' parameters are fresh or the req registers, virtual
parameters at `head` (read off `softTry`, `softEmit`, `softEmitMean`, not executed apart). -/

namespace Formalization.SkaModel.Raw.DownParEmitCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB blocks)
open Formalization.SkaModel.DownParV (virtSoft vArr dpvA)
open Formalization.SkaModel.Raw.DownParCondCheck (reachFrom safeAt)

/-- The facts `[eA, eB, kE, hl, lp, lo, oo, dp]` at the `+soft-emit` of `s` from `g` to `g'`. -/
def emitFacts (V : List (Nat × List Nat)) (g g' : Comp.Gen TM) (s : SoftCall) : List Bool :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap g.blocks)
  let a' := mkBlk (Formalization.Compiler.TreapMap.tap g'.blocks)
  let n := max a.size a'.size
  let isE := fun x => getB a x != getB a' x
  let va' := vArr a'.size V
  let rl := reachFrom a s.last
  let ro := reachFrom a s.out
  [(blocks a').all fun (y, b) => !isE y || (Opt.getJmps b.fin).all fun j =>
      let rs := Opt.jmpRegs j
      rs.isEmpty || safeAt a' va' rs (reachFrom a' j.there),
   (blocks a).all fun (y, b) => isE y || (Opt.getJmps b.fin).all fun j =>
      let rs := Opt.jmpRegs j
      rs.isEmpty || (let rch := reachFrom a j.there
        (List.range n).all fun w => !(isE w && rch.getD w false) || safeAt a' va' rs (reachFrom a' w)),
   (List.range n).all fun x => !isE x || g.bo ≤ x || x == s.head || x == s.last || x == s.plain ||
      s.aux.map (·.1) == some x,
   (reachFrom a s.head).getD s.last false, rl.getD s.plain false, rl.getD s.out false,
   !(ro.getD s.head false) && !(ro.getD s.last false) && !(ro.getD s.plain false),
   dpvA a' va']

/-- `+soft-done`'s loop, the facts `F V g g' s` of each call with a `req` (with its kind) collected
(`F` is `emitFacts` here, `DownParDistCheck.distFacts` there). -/
def walk (F : List (Nat × List Nat) → Comp.Gen TM → Comp.Gen TM → SoftCall → List Bool)
    (V : List (Nat × List Nat)) : List (Nat × SoftCall) → Comp.Gen TM → List (Nat × List Bool) →
    Option (List (Nat × List Bool))
  | [], _, acc => some acc
  | (o, s) :: rest, g, acc => match (softEmit o s : CM TM Unit) g with
    | Option.none => Option.none
    | some (_, g') => walk F V rest g' (if s.req.isEmpty then acc else (s.kin, F V g g' s) :: acc)

/-- Along `finishLFCS2` at `pes = ~`: the facts of every call, where `+soft-done` does not drop. -/
def stagesE (F : List (Nat × List Nat) → Comp.Gen TM → Comp.Gen TM → SoftCall → List Bool) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) :
    Option (List (Nat × List Bool)) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        if g3.g.drop then some [] else
        let sf := Formalization.Compiler.TreapMap.tap g3.soft
        walk F (virtSoft sf) sf g3.g []

/-- Per set: records, finishes that return, and per kind (`%call`, `%tail`, `%mean`) the calls with a
`req` and the calls failing each of the eight facts. -/
def tallyE (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × List (Nat × List Nat) :=
  let xs := rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => stagesE emitFacts (env g g.d d) snd d.nm d.ord d.cape
  let cs := xs.flatten
  (rs.length, xs.length, (List.range 3).map fun k =>
    let ck := cs.filter (·.1 == k)
    (ck.length, (List.range 8).map fun i => (ck.filter fun c => c.2.getD i false == false).length))

-- THE CHECK, per set: per kind (`%call`, `%tail`, `%mean`) the calls with a `req` and the calls failing
-- `[eA, eB, kE, hl, lp, lo, oo, dp]`: NOTHING FAILS but `lo` at every `%tail` (a tail call has no
-- `out` to reach: its `pes` block is a jump out of the formula)
#guard tallyE Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd =
  (257, 257, [(3, [0, 0, 0, 0, 0, 0, 0, 0]), (27, [0, 0, 0, 0, 0, 27, 0, 0]), (5, [0, 0, 0, 0, 0, 0, 0, 0])])
#guard tallyE Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd =
  (171, 171, [(32, [0, 0, 0, 0, 0, 0, 0, 0]), (44, [0, 0, 0, 0, 0, 44, 0, 0]), (0, [0, 0, 0, 0, 0, 0, 0, 0])])
#guard tallyE Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM =
  (55, 55, [(23, [0, 0, 0, 0, 0, 0, 0, 0]), (8, [0, 0, 0, 0, 0, 8, 0, 0]), (3, [0, 0, 0, 0, 0, 0, 0, 0])])

end Formalization.SkaModel.Raw.DownParEmitCheck
