import checks.Glue.BakeDirCheck

/-! # `DirFragDone` beyond the 84 members, EXECUTED (track B21, 2026-12-09, about 25 s)

`DirFragDone` (`Glue/DirFrag.lean`) is asked of every annotated nomm of `DirFrag` outside `HalfAnn`.
Beyond the 84 members, on the 501 `%done` compiles of real code (`BakeDirCheck.dones3`, each at its
env): 164 are in `DirFrag` (`dfc` code 0), 160 of them in `HalfAnn` (`halfAnnB`; 154 in `TailAnn`).
The 4 others are four records of ONE nomm, `[6 [5 [1 k] [0 28]] [1 k'] [p q]]` with `q` a hinted
`TailAnn` chain that calls at its tail (`[7 [10 [28 [0 57]] [0 1]] CALL]`) and `p` pure, `shapeOK`, NOT
of `consShape` (`[7 [[0 29] [0 1]] [7 [10 [6 [0 120]] [0 2]] [7 [0 1] [4 [0 6]]]]]`: a `%10` of
`consShape` parts and a `%4`), so `p`'s half is parked behind `q` and `NextAnn`'s parked heads (`pOK`,
`consShape`) miss it.  At the 4 the run fact's testable parts hold: the run under `%done` returns with
the jump and the labels apart (2 entries), and the compiler's `%done` finish (`finishLFCS2`, `pes = ~`)
agrees with `+mink` on 10 subjects each (40 runs; 694 over the 164, none bad).  With `NextAnn`'s parked
head widened to any pure `shapeOK` nomm (`halfAnnW`, which a proof would take with that head in
`NextG7` at the parked goal: `TenShapeG7` widened from `tenShape` to `Frag0`), all 164 and the 84
members are in it. -/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.SccLoop.SoftAgreeCheck
open Formalization.SkaModel.BakeRun Formalization.SkaModel.SccLoop.BakeTabCheck
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.SkaModel.SccLoop.BakeDoneCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- Per `%done` record in `DirFrag`: `halfAnnB`, `tailAnnB`, the shape flags (only at the tail, a
call in a `%6` test, a `%10`, `%6`-free), the run row, the contract runs at `pes = ~`. -/
def rowB21 (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Bool × (Bool × Bool × Bool × Bool) × (Bool × Bool × Nat) × List Nat) :=
  (decode r).bind fun d =>
    let e := env r d
    if codeU (dfc e d.nm) != 0 then none else
    let k := Sock.mk d.cape d.data
    let runs : List Nat :=
      match runLCS2 (S := LS) (Map := TreapMap mugF) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
      | Option.none => [99]
      | some (nex, g1) =>
        match (shapeColT nex.laz d.cape).bind fun ord => (needOrdAllocRegs ord g1.g).map fun x => (ord, x) with
        | Option.none => [98]
        | some (ord, _, _) =>
          match finishLFCS2 (S := LS) (Map := TreapMap mugF) e snd TreapMap.tap d.nm ord d.cape
              (fun n => bakeNeed n k) Option.none with
          | some s => runAll e.need (folOf d.nm) d.cape d.data s
          | Option.none => [97]
    some (halfAnnB e d.nm, tailAnnB d.nm, (tailOnly d.nm, callInTest d.nm, hasTen d.nm, sixCount d.nm == 0),
      labRow e d.nm, runs)

def rowsB21 := HintRegCheck.regs.filterMap (fun g => rowB21 (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
  HintSoftCheck.regs.filterMap (fun g => rowB21 (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
  HintSoftCheck.regsM.filterMap (fun g => rowB21 (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
  HintSoftCheck.regsO.filterMap (fun g => rowB21 (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)

def shp : Nomm → String
  | Nomm.cons p q => "[" ++ shp p ++ " " ++ shp q ++ "]"
  | Nomm.n7 p q => "7(" ++ shp p ++ " " ++ shp q ++ ")"
  | Nomm.n6 c a b => "6(" ++ shp c ++ " " ++ shp a ++ " " ++ shp b ++ ")"
  | Nomm.n10 a v q => "T" ++ toString a ++ "(" ++ shp v ++ " " ++ shp q ++ ")"
  | Nomm.n2 p _ (some _) => "C(" ++ shp p ++ ")"
  | Nomm.n2 p q Option.none => "2(" ++ shp p ++ " " ++ shp q ++ ")"
  | Nomm.n5 p q => "5(" ++ shp p ++ " " ++ shp q ++ ")"
  | Nomm.n3 p => "3(" ++ shp p ++ ")"
  | Nomm.n4 p => "4(" ++ shp p ++ ")"
  | Nomm.n0 a => "0." ++ toString a
  | Nomm.n1 _ => "1"
  | _ => "?"

def nextAnnW (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => nextAnnB env (Nomm.cons p q) ||
    (hinted env.cod q == some true && p.pure && shapeOK p && nextAnnB env q)
  | nm => nextAnnB env nm

def halfAnnW (env : CallEnv) : Nomm → Bool
  | Nomm.n6 c a b => halfAnnB env (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnW env a && halfAnnW env b)
  | Nomm.cons p q => halfAnnB env (Nomm.cons p q) || nextAnnW env (Nomm.cons p q)
  | nm => halfAnnB env nm

def rowsW := HintRegCheck.regs.filterMap (fun g => (decode g.d).map fun d => (HintRegCheck.envG g g.d d, d.nm)) ++
  HintSoftCheck.regs.filterMap (fun g => (decode g.d).map fun d => (HintSoftCheck.envG g g.d d, d.nm)) ++
  HintSoftCheck.regsM.filterMap (fun g => (decode g.d).map fun d => (HintSoftCheck.envM g g.d d, d.nm)) ++
  HintSoftCheck.regsO.filterMap (fun g => (decode g.d).map fun d => (HintSoftCheck.envO g g.d d, d.nm))
def dirW := rowsW.filter fun (e, nm) => codeU (dfc e nm) == 0
def outs := rowsB21.filter (!·.1)

-- 164 `%done` compiles in `DirFrag`, 160 in `HalfAnn`, 154 in `TailAnn`
#guard (rowsB21.length, (rowsB21.filter (·.1)).length, (rowsB21.filter (·.2.1)).length) = (164, 160, 154)
-- the 4 outside: calls off the tail, none in a `%6` test, a `%10`, a `%6`; ONE nomm
#guard outs.all fun r => r.2.2.1 == (false, false, true, false)
#guard ((dirW.filter fun (e, nm) => !halfAnnB e nm).map fun (_, nm) => shp nm).eraseDups =
  ["6(5(1 0.28) 1 [7([0.29 0.1] 7(T6(0.120 0.2) 7(0.1 4(0.6)))) 7(T28(0.57 0.1) C(0.1))])"]
-- the run returns, the jump and the labels apart, 2 entries; the contract: 40 runs agree there, 694 over the 164
#guard outs.all fun r => r.2.2.2.1 == (true, true, 2)
#guard (BakeRun.tally (outs.map (·.2.2.2.2)).flatten, (outs.map (·.2.2.2.2)).flatten.all (· < 7)) =
  ([40, 0, 0, 0, 0, 0, 0], true)
#guard BakeRun.tally (rowsB21.map (·.2.2.2.2)).flatten = [694, 0, 0, 0, 0, 315, 631]
-- the parked head widened to any pure `shapeOK` nomm: all 164, and the 84 members
#guard ((dirW.filter fun (e, nm) => halfAnnW e nm).length, (memberEnvs.filter fun (e, nm) => halfAnnW e nm).length) =
  (164, 84)

end Formalization.SkaModel.SccLoop.BakeDirCheck
