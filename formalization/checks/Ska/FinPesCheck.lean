import checks.Ska.DoneFinCheck

/-! # The facts the pessimized finish's `DefOnceR` asks, EXECUTED (track K1b, TEST ONLY)

`Compiler.totInv_finishLFCS2_treap` asked `DefOnceR` of the straight at a pessimized need
(`pes = some`) as a premise (`hO`); track K1b proves it by counting `+coerce-soft`
(`Raw.defOnceR_finPes`): at the state `g4` handed to `finPes`, the registers of the residual need
`(bake nedFinal).1` are distinct, below `re`, defined by no block and no key of `cond`
(`GXD keyDK`); `+coerce-soft` then defines each of them at most once (its `mov`s, the fresh
`hed`/`tal`, `+soft-cons`'s fresh registers), so that after it no register has two definitions
and none is a key of `cond` (`DefUniq`, `KeyDefFree`), and the straight has `DefUniq`.

Executed here at the pessimized finishes of `DoneFinCheck.lean` (the 501 `%done` runs of the
registered corpus, every previous entry tried where the kept join differs from the new need,
909 pairs), over the treaps: `pesFacts` = [at `g4`: the residual's registers distinct, below `re`,
undefined, not keys; after `+coerce-soft`: the definitions of the blocks distinct, none a key of
`cond`; the straight's definitions distinct].

Result: NOTHING FAILS at the 909 pessimized finishes (434, 338, 102, 35). -/

namespace Formalization.SkaModel.SccLoop.FinPesCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)

abbrev TM := TreapMap mugF

/-- Every definition of the blocks (parameters and op destinations), with repeats. -/
def defsAll (bl : TM Blob) : List Nat := (TreapMap.tap bl).flatMap fun (_, b) => Opt.blockDefs b

/-- The seven facts at one pessimized finish (`none` when a stage does not answer). -/
def pesFacts (env : CallEnv) (d : Dec) (nex : NextL LS) (g1 : GenSf TM) (ord : NeedOrd) (b : Bell)
    (np : NeedOrd) : Option (List Bool) :=
  (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
    let bak := bakeNeed nedFinal (Sock.mk d.cape d.data)
    (coerceLazyLS nedFinal d.cape nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
      (softDone softEmit TreapMap.tap g3).bind fun g3' =>
      (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
        let fl := flattenNeed bak.1
        let d4 := defsAll g4.blocks
        (coerceSoftM b (env.ring b) np bak.1 nex.th.there g4).bind fun ((nd, first), g') =>
          let d' := defsAll g'.blocks
          (toStraightF g'.cond g'.blocks nd first).map fun c =>
            [fl.Nodup, fl.all (· < g4.re), fl.all (!d4.contains ·),
             fl.all fun y => (HoonMap.get g4.cond y).isNone,
             d'.Nodup, d'.all fun y => (HoonMap.get g'.cond y).isNone, (defsAll c.blocks).Nodup]

/-- Per record: the facts at every pessimized finish tried (as `DoneFinCheck.doneFin`). -/
def recFacts (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    List (Option (List Bool)) :=
  match decode r with
  | Option.none => []
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => []
    | some (nex, g1) =>
      match (shapeColT nex.laz d.cape).bind fun ord => (needOrdAllocRegs ord g1.g).map fun x => (ord, x) with
      | Option.none => []
      | some (ord, nedF, _) =>
        let new := needToOrd (bakeNeed nedF (Sock.mk d.cape d.data)).1
        let b : Bell := ⟨Sock.mk d.cape d.data, Noun.atom 0⟩
        ((prevs d).filter fun p => msgOrdKept new p d.cape != new).map fun p =>
          pesFacts e d nex g1 ord b (msgOrdKept new p d.cape)

def all7 : List Bool := [true, true, true, true, true, true, true]

/-- Per set: the pessimized finishes run, and those failing a fact (or not answering). -/
def tally (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat :=
  let xs := rs.flatMap fun g => recFacts (env g) snd g.d
  (xs.length, (xs.filter fun x => x != some all7).length)

-- THE CHECK: 434 / 338 / 102 / 35 pessimized finishes, none failing
#guard tally HintRegCheck.regs HintRegCheck.envG HintRegCheck.snd = (434, 0)
#guard tally HintSoftCheck.regs HintSoftCheck.envG HintSoftCheck.snd = (338, 0)
#guard tally HintSoftCheck.regsM HintSoftCheck.envM HintSoftCheck.sndM = (102, 0)
#guard tally HintSoftCheck.regsO HintSoftCheck.envO HintSoftCheck.sndO = (35, 0)

end Formalization.SkaModel.SccLoop.FinPesCheck
