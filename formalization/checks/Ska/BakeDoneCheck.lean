import checks.Ska.DoneFinCheck
import checks.Ska.BakeRun

/-! # The compiler's own n-ary final pass bakes rarely; the contract with the immediates, EXECUTED
(track B1, 2026-12-07, TEST FIRST)

At the 501 `%done` runs of `DoneFinCheck` (the dumps of `sccreal.py`), the compiler's `ned-final`
(dumped; `+shape-collapse` of the run's lazy need, NOT baked) is baked by `bakeNeed` under the bell's
sock.  The residual's shape is the dumped `need-new` at all 501 (the model of `+bake-need` is the
compiler's); a register is baked at 3, exactly the 3 where the dumped shape is not a fixed point of
`+bake-need-ord` (`Glue.bakeGo_fix`).  All 3 have a direct call (outside the n-ary parts of `FN15`).

At those 3, the soft finish `finishLFCS2` at the bake `bakeNeed · less` (as `FinNeedAllocCheck`: at
`pes = ~` and at every pessimized need) answers, and its run on 10 subjects of the bell (`BakeRun`; the
formula is the nomm's, `folOf`) agrees with `+mink` wherever both answer: the immediates are the sock's
nouns, and nothing fails. -/

namespace Formalization.SkaModel.SccLoop.BakeDoneCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.SkaModel.BakeRun
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- Per record: (`ned-final` bakes, the residual's shape is the dumped `need-new`, the dumped shape is
a bake fixed point, a direct call). -/
def row (d : Dec) : Bool × Bool × Bool × Bool :=
  let k := Sock.mk d.cape d.data
  let b := bakeNeed d.nedF k
  (!b.2.isEmpty, needToOrd b.1 == d.nn, bakeNeedOrd d.ord k == d.ord, hasDir d.nm)

/-- The runs of every finish of a record whose `ned-final` bakes (`none` when it does not). -/
def runsRec (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (List (List Nat)) :=
  (decode r).bind fun d =>
    let k := Sock.mk d.cape d.data
    if (bakeNeed d.nedF k).2.isEmpty then none else
    let e := env r d
    some <| match runLCS2 (S := LS) (Map := TreapMap mugF) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => [[]]
    | some (nex, g1) =>
      match (shapeColT nex.laz d.cape).bind fun ord => (needOrdAllocRegs ord g1.g).map fun x => (ord, x) with
      | Option.none => [[]]
      | some (ord, nedF, _) =>
        let new := needToOrd (bakeNeed nedF k).1
        let b : Bell := ⟨k, Noun.atom 0⟩
        let fin := fun pes => finishLFCS2 (S := LS) (Map := TreapMap mugF) e snd TreapMap.tap d.nm ord d.cape
          (fun n => bakeNeed n k) pes
        ((Option.none :: (prevs d).filterMap fun p =>
            let np := msgOrdKept new p d.cape
            if np == new then Option.none else some (some (b, np))).map fun pes =>
          match fin pes with
          | some s => runAll e.need (folOf d.nm) d.cape d.data s
          | Option.none => [])

def decs : List Dec :=
  (HintRegCheck.regs.map (·.d) ++ HintSoftCheck.regs.map (·.d) ++ HintSoftCheck.regsM.map (·.d) ++
    HintSoftCheck.regsO.map (·.d)).filterMap decode

def allRuns : List (List (List Nat)) :=
  HintRegCheck.regs.filterMap (fun g => runsRec (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
  HintSoftCheck.regs.filterMap (fun g => runsRec (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
  HintSoftCheck.regsM.filterMap (fun g => runsRec (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
  HintSoftCheck.regsO.filterMap (fun g => runsRec (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)

-- 501 records; 3 bake; the residual's shape is `need-new` at all; the shape is fixed at 498, and a
-- record bakes exactly where it is not; the 3 have a direct call
#guard (decs.length, (decs.filter (row · |>.1)).length, (decs.filter (row · |>.2.1)).length,
  (decs.filter (row · |>.2.2.1)).length) = (501, 3, 501, 498)
#guard decs.all fun d => (row d).1 == !(row d).2.2.1
#guard (decs.filter (row · |>.1)).all (row · |>.2.2.2)
-- the 3: two finishes each (`pes = ~` and one pessimized need), 10 subjects each: all 60 runs agree
#guard allRuns.map List.length = [2, 2, 2]
#guard BakeRun.tally allRuns.flatten.flatten = [60, 0, 0, 0, 0, 0, 0]

end Formalization.SkaModel.SccLoop.BakeDoneCheck
