import checks.Ska.DownParV
import checks.Ska.RawStGenCheck

/-! # `DPV`, `DownPar` with virtual parameters, EXECUTED at the finish (track C2, TEST ONLY)

`Compiler.totInv_finishLFCS2_treap` (`Ska/TotInvFinish.lean`) asks `Opt.DownPar c.blocks` of the
straight.  `DownParV.lean` states the run invariant behind it, `DPV`: no jump passes a register that a
block reachable from its target defines or will define (a parameter, an op's destination, a register
of the sure need of a node of the goal's lazy tree entered there (the root at the goal's target), or
of a req need of a soft call whose head it is).  Here it is asked of the model's states at every
registered compile (the three sets of `RawStGenCheck`: 257, 171, 55), at every stage of
`finishLFCS2` at `pes = ~` (its text, as `TotInvGenCheck.statesE`):

| # | the state | the tree | the soft map |
|---|---|---|---|
| 0 | after the run (`runLCS2` from `%done`) | the result's, at its target | the run's |
| 1 | after `+need-ord-alloc-regs` | the same | the same |
| 2 | after `+coerce-lazy` (the tree is met: its needs are ops or req needs now) | none | the state's |
| 3 | after `+soft-done` | none | none |
| 4 | after the baked immediates (`addOps`) | none | none |
| 5 | the straight `finPes` returns (`+to-straight`'s renaming) | none | none |

For each stage two clauses: `DPV` (`dpvSt`) and the age form (`ageB`: every argument of a jump is
YOUNGER, a larger register, than every parameter of a block reachable from its target; the
reading "by register age against `re`").

**Result** (the guards below): `DPV` holds at every stage of all 483 compiles.  The age form
FAILS: after the run at 0 / 9 / 2 compiles (`+sect` threads a register `d` defined in a branch
into the join, whose new parameter, made by `+re` there, is younger than `d`; smallest: the set
`soft`, a 517-cell formula, block 12 passes `r14` to the join 13 whose parameter is `r27`, `re = 28`),
and after `+soft-done` at 3 / 33 / 8 (a `+soft-try` merge takes the flag of the try before it,
older than its own).  So no rank by age holds; `DPV` names the definitions instead. -/

namespace Formalization.SkaModel.Raw.DownParRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk blocks)
open Formalization.SkaModel.DownParV

/-- The age form: from every jump with arguments `rs`, every parameter `p` of a reachable block is
older than every argument (`p < r`). -/
def ageB (l : List (Nat × Blob)) : Bool :=
  let a := mkBlk l
  (blocks a).all fun (_, b) => (Opt.getJmps b.fin).all fun j =>
    let rs := Opt.jmpRegs j
    rs.isEmpty || safeGoV a (Array.replicate a.size []) (fun p => rs.any (· ≤ p)) (a.size + 2) [j.there]
      ((Array.replicate a.size false).setIfInBounds j.there true)

-- the age form sees a parameter at least as young as an argument below the jump
#guard (ageB (base [5] [] []), ageB (base [6] [] []), ageB (base [] [4] []), ageB (base [] [] [])) =
  (false, false, true, true)

/-- `[DPV, age]` of the blocks `bl` with the tree `T` and the soft map `sf`. -/
def both (bl : TM Blob) (T : Option (Lazy LS × Nat)) (sf : List (Nat × SoftCall)) : List Bool :=
  let l := Formalization.Compiler.TreapMap.tap bl
  [dpvSt l T sf, ageB l]

/-- The stages of `finishLFCS2` at `pes = ~` (the table above). -/
def stages (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (List (List Bool)) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    let T := some (nex.laz, nex.th.there)
    let sf1 := Formalization.Compiler.TreapMap.tap g1.soft
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit Formalization.Compiler.TreapMap.tap g3).bind fun g3' =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          some [both g1.g.blocks T sf1, both g2.blocks T sf1,
            both g3.g.blocks Option.none (Formalization.Compiler.TreapMap.tap g3.soft),
            both g3'.blocks Option.none [], both g4.blocks Option.none [],
            match finPes env.ring Option.none bak.1 nex.th.there g4 with
            | some s => both s.blocks Option.none []
            | Option.none => []]

/-- Per set: records, finishes that return, and per stage the records failing `DPV` and the age form. -/
def tally (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × List (List Nat) :=
  let xs := rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => stages (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))
  (rs.length, xs.length, (List.range 6).map fun k => (List.range 2).map fun i =>
    (xs.filter fun x => ((x.getD k []).getD i false) == false).length)

-- THE CHECK, per set: records, finishes that return, and per stage (after the run, after
-- `+need-ord-alloc-regs`, after `+coerce-lazy`, after `+soft-done`, after the immediates, the straight)
-- the records failing `[DPV, age]`: `DPV` NEVER fails; the age form fails after the run (`+sect`) and
-- more after `+soft-done` (the tries' flags)
#guard tally Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd =
  (257, 257, [[0, 0], [0, 0], [0, 0], [0, 3], [0, 3], [0, 3]])
#guard tally Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd =
  (171, 171, [[0, 9], [0, 9], [0, 9], [0, 33], [0, 33], [0, 33]])
#guard tally Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM =
  (55, 55, [[0, 2], [0, 2], [0, 2], [0, 8], [0, 8], [0, 8]])

end Formalization.SkaModel.Raw.DownParRunCheck
