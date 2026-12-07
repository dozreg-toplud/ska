import checks.Ska.DownParRunCheck

/-! # The facts `DownPar` of the finish asks, EXECUTED (track C3, TEST ONLY)

On the registered corpus (the three sets of `RawStGenCheck`: 257, 171, 55), along `finishLFCS2` at
`pes = ~` (as `DownParRunCheck.stages`):

1. **Where `+soft-done` starts** (the state after `+coerce-lazy`), for every soft call of kind `%call`
   (`0`) or `%mean` (`2`), the block `plain` ends in a hop, and its target is EXACTLY `out`, or at
   least REACHES `out` (`DownParV.downParV_grow` for `+soft-emit`'s re-ending of `plain`: old jumps
   that reach `plain` reach no new old label).  RESULT: exactly `out` at all 68 such calls.
2. **At the state handed to `finPes`** (after the immediates), the renaming facts of `+to-straight`:
   `KeyDefFree` (track O41: no register a block defines, a parameter or an op's destination, is a key
   of `cond`), `ArgNoKey` (no argument of a jump is a key of `cond`) and `ArgDefd` (every argument of
   a jump is defined in the blocks).  `KeyDefFree` and `ArgNoKey` give `UnproxyArgPar`
   (`Raw.unproxyArgPar_of`).  RESULT: `KeyDefFree` and `ArgNoKey` hold at all 483 compiles;
   `ArgDefd` FAILS at 160 (an argument may be a register of the entry's need, defined by no block).
-/

namespace Formalization.SkaModel.Raw.DownParSoftCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB blocks)
open Formalization.SkaModel.DownParV

/-- A register no block uses: the mark of the search. -/
def mark : Nat := 2 ^ 62

/-- `y` is reached from `x` (reflexive): the search of `safeGoV` meets the mark put at `y`. -/
def reachB (a : Blk) (x y : Nat) : Bool :=
  !(safeGoV a ((Array.replicate a.size []).setIfInBounds y [mark]) (· == mark) (a.size + 2) [x]
    ((Array.replicate a.size false).setIfInBounds x true))

#guard (reachB (mkBlk (base [] [] [])) 2 3, reachB (mkBlk (base [] [] [])) 3 2,
  reachB (mkBlk (base [] [] [])) 2 2) = (true, false, true)

/-- Per soft call of kind `%call` or `%mean`: `[exact, reaches]` (`plain` hops to `out`, or its
target reaches `out`). -/
def plainOut (bl : TM Blob) (sf : List (Nat × SoftCall)) : List (List Bool) :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap bl)
  (sf.filter fun (_, s) => s.kin == 0 || s.kin == 2).map fun (_, s) =>
    match getB a s.plain with
    | some ⟨_, _, Termin.hop t⟩ => [t.there == s.out, reachB a t.there s.out]
    | _ => [false, false]

/-- `[KeyDefFree, ArgNoKey, ArgDefd]` of the blocks and `cond`. -/
def keysB (bl : TM Blob) (cond : TM (Nat × List Nat)) : List Bool :=
  let l := Formalization.Compiler.TreapMap.tap bl
  let isKey := fun r => (HoonMap.get cond r).isSome
  let defs := l.flatMap fun (_, b) => b.par ++ b.body.filterMap Opt.aliasDst
  let args := l.flatMap fun (_, b) => (Opt.getJmps b.fin).flatMap Opt.jmpRegs
  [defs.all (!isKey ·), args.all (!isKey ·), args.all (defs.contains ·)]

/-- Along `finishLFCS2` at `pes = ~`: the `plainOut` rows at the start of `+soft-done`, and `keysB`
at the state handed to `finPes`. -/
def stagesK (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (List (List Bool) × List Bool) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit Formalization.Compiler.TreapMap.tap g3).bind fun g3' =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          some (plainOut g3.g.blocks (Formalization.Compiler.TreapMap.tap g3.soft), keysB g4.blocks g4.cond)

/-- Per set: records, finishes that return, soft calls of kind `%call` / `%mean` at `+soft-done`,
those whose `plain` does not hop to `out` exactly, those whose `plain` does not reach `out`, and the
records failing `KeyDefFree`, `ArgNoKey`, `ArgDefd`. -/
def tallyK (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => stagesK (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))
  let po := xs.flatMap (·.1)
  (rs.length, xs.length, po.length, (po.filter fun r => r.getD 0 false == false).length,
    (po.filter fun r => r.getD 1 false == false).length,
    (List.range 3).map fun i => (xs.filter fun x => x.2.getD i false == false).length)

-- THE CHECK, per set: every finish returns; at `+soft-done` 8 / 32 / 28 soft calls of kind `%call` or
-- `%mean`, and `plain` hops EXACTLY to `out` at every one; `KeyDefFree` and `ArgNoKey` never fail;
-- `ArgDefd` fails at 66 / 74 / 20 records (an argument may be a register of the entry's need)
#guard tallyK Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd = (257, 257, 8, 0, 0, [0, 0, 66])
#guard tallyK Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd = (171, 171, 32, 0, 0, [0, 0, 74])
#guard tallyK Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM = (55, 55, 28, 0, 0, [0, 0, 20])

end Formalization.SkaModel.Raw.DownParSoftCheck
