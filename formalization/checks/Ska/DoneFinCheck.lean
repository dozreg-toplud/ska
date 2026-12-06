import checks.Ska.SccLoopHintSoftCheck

/-! # What the fields `run` (M2.2) and `ans` (M2.4) still ask, executed (track W8, TEST ONLY)

`Compiler.MemFinS2` (the field `LoopLeft.run`) and `Glue.OneAnsT` (the field `TableLeaves.ans`) ask
of the model's `%done` compile of a member: the run `runLCS2` from `gen0` answers, its jump passes
no argument (`nex.th.args = []`), and at the `ord` that the collapse (`shapeColT`, to its fixed
point) returns, `+need-ord-alloc-regs` answers and the finisher `finishLFCS2` answers, plainly
(`pes := ~`) and (`run` only) at the pessimized need `msgOrdKept new prev cape` where it differs
from `new` (the need of the bake of the allocated need).

Executed here at the 501 `%done` runs of `SureNormCheck.lean` (the registered corpus of
`SccLoopHintRegCheck.lean`, 257, and `SccLoopHintSoftCheck.lean`, 171 + 55 + 18), at their
environments (the dump's rings, `sof` per call), over the treaps (`TreapMap mugF`, `TreapMap.tap`,
as the statements are): `doneFin` = [the run answers, no argument, `shapeColT` answers,
`needOrdAllocRegs` answers, `finishLFCS2` at `~` answers, `finishLFCS2` at every pessimized need
tried answers].  The previous entries tried: the dumped one (`prev` of the record, where the
compiler had one), `[%none ~]` and `[%this ~]`.  The bell of the pessimized finish is the record's
sock with the formula `0` (no ring: a ring changes the op of the jump of `+coerce-soft`, not
whether it answers).

Result: NOTHING FAILS.  All six facts hold at all 501 `%done` runs, and the pessimized finish
answers at all 909 (record, previous entry) pairs where the kept join differs from the new need
(434, 338, 102, 35 in the four sets). -/

namespace Formalization.SkaModel.SccLoop.DoneFinCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- the previous entries the pessimized finish is tried at -/
def prevs (d : Dec) : List NeedOrd :=
  (match d.prev with | some p => [p] | Option.none => []) ++ [NeedOrd.none, NeedOrd.this]

/-- `finishLFCS2` over the treaps answers -/
def finAt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (d : Dec) (ord : NeedOrd)
    (pes : Option (Bell × NeedOrd)) : Bool :=
  (finishLFCS2 (S := LS) (Map := TreapMap mugF) env snd TreapMap.tap d.nm ord d.cape
    (fun n => bakeNeed n (Sock.mk d.cape d.data)) pes).isSome

/-- the facts `run` and `ans` ask at the `%done` run of a record -/
def doneFin (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TreapMap mugF) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => [false]
    | some (nex, g1) =>
      match shapeColT nex.laz d.cape with
      | Option.none => [true, nex.th.args.isEmpty, false]
      | some ord =>
        match needOrdAllocRegs ord g1.g with
        | Option.none => [true, nex.th.args.isEmpty, true, false]
        | some (nedF, _) =>
          let new := needToOrd (bakeNeed nedF (Sock.mk d.cape d.data)).1
          let b : Bell := ⟨Sock.mk d.cape d.data, Noun.atom 0⟩
          [true, nex.th.args.isEmpty, true, true, finAt e snd d ord Option.none,
           (prevs d).all fun p =>
             let np := msgOrdKept new p d.cape
             np == new || finAt e snd d ord (some (b, np))]

def all6 : List Bool := [true, true, true, true, true, true]

/-- how many pessimized finishes a record runs (the kept join differs from the new need) -/
def pesN (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Nat :=
  match decode r with
  | Option.none => 0
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => 0
    | some (nex, g1) =>
      match (shapeColT nex.laz d.cape).bind fun ord => needOrdAllocRegs ord g1.g with
      | Option.none => 0
      | some (nedF, _) =>
        let new := needToOrd (bakeNeed nedF (Sock.mk d.cape d.data)).1
        ((prevs d).filter fun p => msgOrdKept new p d.cape != new).length

#guard HintRegCheck.regs.all fun g => doneFin (HintRegCheck.envG g) HintRegCheck.snd g.d == all6
#guard HintSoftCheck.regs.all fun g => doneFin (HintSoftCheck.envG g) HintSoftCheck.snd g.d == all6
#guard HintSoftCheck.regsM.all fun g => doneFin (HintSoftCheck.envM g) HintSoftCheck.sndM g.d == all6
#guard HintSoftCheck.regsO.all fun g => doneFin (HintSoftCheck.envO g) HintSoftCheck.sndO g.d == all6

-- the records counted (257, 171, 55, 18) and the pessimized finishes run
#guard (HintRegCheck.regs.length, HintSoftCheck.regs.length, HintSoftCheck.regsM.length,
  HintSoftCheck.regsO.length) = (257, 171, 55, 18)
#guard ((HintRegCheck.regs.map fun g => pesN (HintRegCheck.envG g) HintRegCheck.snd g.d).sum,
  (HintSoftCheck.regs.map fun g => pesN (HintSoftCheck.envG g) HintSoftCheck.snd g.d).sum,
  (HintSoftCheck.regsM.map fun g => pesN (HintSoftCheck.envM g) HintSoftCheck.sndM g.d).sum,
  (HintSoftCheck.regsO.map fun g => pesN (HintSoftCheck.envO g) HintSoftCheck.sndO g.d).sum) = (434, 338, 102, 35)

end Formalization.SkaModel.SccLoop.DoneFinCheck
