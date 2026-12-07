import checks.Ska.DoneFinCheck

/-! # The need of every straight of the n-ary soft finish is `OrdAlloc` (track T7, 2026-12-07, TEST FIRST)

`hA : CalleeNeedsAlloc (UnaryRun ArP)` (`Glue/Answers17.lean`) asks `Comp.OrdAlloc` of every need the
gate record's environment gives a callee the key's run reads.  Those needs are read (`NeedRead`, the
record's `callees`) from the n-ary straights of the cache or of the map `+compile-scc-in` returns, and
the straights the compiler adds there are the soft model's finish `finishLFCS2` (the links `sccRet`,
`FinW`).  So one leaf of `hA` is a fact of the model alone: the need of every straight `finishLFCS2`
returns at the bake `bakeNeed · less` is `OrdAlloc`, at `pes = ~` with no premise and at
`pes = [b np]` where `np` is (it is `np`: `finishLFCS2_pes_need`).  Proved in
`lemmas/Glue/LeftMap.lean` (`finishLFCS2_need_alloc`).

Executed here first at the 501 `%done` runs of `DoneFinCheck.lean` (257 + 171 + 55 + 18), at
`pes = ~` and at every pessimized need `msgOrdKept new p cape` that differs from `new` (909): the
finish answers, its need passes `ordAllocB` (the two `?<` of `+need-ord-alloc-regs`), and at a
pessimized finish it is the pessimized need.  Result: NOTHING FAILS (1,410 straights). -/

namespace Formalization.SkaModel.SccLoop.FinNeedAllocCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- per straight of the record's finishes: it answers, its need is `OrdAlloc`, and at a pessimized
finish it is the pessimized need -/
def needAlloc (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TreapMap mugF) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => []
    | some (nex, g1) =>
      match (shapeColT nex.laz d.cape).bind fun ord => (needOrdAllocRegs ord g1.g).map fun x => (ord, x) with
      | Option.none => []
      | some (ord, nedF, _) =>
        let k := Sock.mk d.cape d.data
        let new := needToOrd (bakeNeed nedF k).1
        let b : Bell := ⟨k, Noun.atom 0⟩
        let fin := fun pes => finishLFCS2 (S := LS) (Map := TreapMap mugF) e snd TreapMap.tap d.nm ord d.cape
          (fun n => bakeNeed n k) pes
        (match fin Option.none with | some s => ordAllocB s.need | Option.none => false) ::
          (prevs d).filterMap fun p =>
            let np := msgOrdKept new p d.cape
            if np == new then Option.none else
            some (match fin (some (b, np)) with | some s => ordAllocB s.need && s.need == np | Option.none => false)

def allRecs : List (List Bool) :=
  HintRegCheck.regs.map (fun g => needAlloc (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
  HintSoftCheck.regs.map (fun g => needAlloc (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
  HintSoftCheck.regsM.map (fun g => needAlloc (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
  HintSoftCheck.regsO.map (fun g => needAlloc (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)

-- THE CHECK: every straight answers and passes; 501 plain finishes, 909 pessimized
#guard allRecs.all (·.all id)
#guard (allRecs.length, (allRecs.map List.length).sum) = (501, 1410)

end Formalization.SkaModel.SccLoop.FinNeedAllocCheck
