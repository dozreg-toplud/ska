import checks.Ska.DownParSoftCheck

/-! # `ArgNoKey` and the keys of `cond` along the finish, EXECUTED (track K2, TEST ONLY)

On the registered corpus (the three sets of `RawStGenCheck`: 257, 171, 55), along `finishLFCS2` at
`pes = ~` (as `DownParSoftCheck.stagesK`), at the end of the run (`g1`) and at the state handed to
`finPes` (`g4`):

1. `cond` has a key below `re` at `g4` (with `drop` off): there `hK`'s premise shape of
   `downPar_finishLFCS2` (every need `ned`) is false (`Raw.not_pesSt_anyNeed`).
2. `ArgNoKey` at `g1` (the run's end) and at `g4`.
3. `ArgDN` at `g4`: every argument of a jump is defined in the blocks or a register of the residual
   need `(bake nedFinal).1` (cond-free; with `KeyDefFree` and the potential `gxd_finStages` it gives
   `ArgNoKey`).
4. `ValNoKey` at `g1` and `g4`: no value (the read register) of an entry of `cond` is a key.
5. `ArgLt` and `CondBelow` at `g4`: arguments and keys below `re`.

RESULT (about 6 s): 149 of the 483 `FinState`s have a key below `re`; `ArgNoKey` and `ValNoKey` hold at
both states of all 483; `ArgDN` FAILS at 160 (the undefined arguments of `DownParSoftCheck`'s `ArgDefd`
are no registers of the residual need either), so `ArgNoKey` does not reduce to a cond-free closedness
fact; `ArgLt` and `CondBelow` hold.  The run invariant of `ArgNoKey` is `ArgNoKey ∧ ValNoKey ∧
CondBelow ∧ ArgLt` (report `track-K2.md` section 7).
-/

namespace Formalization.SkaModel.Raw.ArgKeyCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB blocks)

/-- The arguments of the jumps of `bl`. -/
def argsOf (bl : TM Blob) : List Nat :=
  (Formalization.Compiler.TreapMap.tap bl).flatMap fun (_, b) => (Opt.getJmps b.fin).flatMap Opt.jmpRegs

/-- The definitions of `bl` (parameters and op destinations). -/
def defsOf' (bl : TM Blob) : List Nat :=
  (Formalization.Compiler.TreapMap.tap bl).flatMap fun (_, b) => b.par ++ b.body.filterMap Opt.aliasDst

/-- `[hasKey, ArgNoKey, ValNoKey]` of a state. -/
def condB (g : Comp.Gen TM) : List Bool :=
  let cl := Formalization.Compiler.TreapMap.tap g.cond
  let isKey := fun r => (HoonMap.get g.cond r).isSome
  [cl.any (fun (k, _) => k < g.re) && !g.drop, (argsOf g.blocks).all (!isKey ·), cl.all fun (_, (v, _)) => !isKey v]

/-- At `g1` and `g4`: `condB g1 ++ condB g4 ++ [ArgDN, ArgLt, CondBelow]` at `g4`. -/
def stagesA (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (List Bool) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit Formalization.Compiler.TreapMap.tap g3).bind fun g3' =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          let ds := defsOf' g4.blocks
          let nd := flattenNeed bak.1
          let as := argsOf g4.blocks
          some (condB g1.g ++ condB g4 ++
            [as.all (fun y => ds.contains y || nd.contains y), as.all (· < g4.re),
             (Formalization.Compiler.TreapMap.tap g4.cond).all fun (k, _) => k < g4.re])

/-- Per set: records, finishes that return, and per column of `stagesA` the records where it is
`false`. -/
def tallyA (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => stagesA (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))
  (rs.length, xs.length, (List.range 9).map fun i => (xs.filter fun x => x.getD i false == false).length)

-- THE CHECK, per set: every finish returns; `cond` has a key below `re` (drop off) at `g4` in 41 / 76 / 32
-- records (column 0 counts those WITHOUT one); `ArgNoKey` and `ValNoKey` never fail at `g1` nor at `g4`;
-- `ArgDN` FAILS at 66 / 74 / 20 (exactly the records where `ArgDefd` fails in `DownParSoftCheck`: an
-- undefined argument is not a register of the residual need either); `ArgLt` and `CondBelow` never fail
#guard tallyA Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd = (257, 257, [216, 0, 0, 216, 0, 0, 66, 0, 0])
#guard tallyA Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd = (171, 171, [95, 0, 0, 95, 0, 0, 74, 0, 0])
#guard tallyA Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM = (55, 55, [23, 0, 0, 23, 0, 0, 20, 0, 0])

end Formalization.SkaModel.Raw.ArgKeyCheck
