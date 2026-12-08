import checks.Ska.RawStRunCheck

/-! # `PLFresh` EXECUTED (track C9p, TEST ONLY)

`lemmas/Ska/DownParVSoftSt.lean`: `PLFresh`, the premise of `newFree_of_epilHist`.  Track C9p, TEST ONLY: "`runLCS2` makes only fresh `plain` / `last`" at every sub-run, on the registered
corpus (the three sets of `RawStRunCheck`).  Modes: `1` every `plain` / `last` after is one before or at least
`bo` before; `2` (non-vacuity) fail where an old (`< bo`) `plain` / `last` is there after; `4` (non-vacuity)
fail where a new one is. -/

namespace Formalization.SkaModel.Raw.PLFrameCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Lazy

def plB (sm : TM SoftCall) (x : Nat) : Bool :=
  (Formalization.Compiler.TreapMap.tap sm).any fun (_, e) => e.plain == x || e.last == x

def labsP (sm : TM SoftCall) : List Nat :=
  (Formalization.Compiler.TreapMap.tap sm).flatMap fun (_, e) => [e.plain, e.last]

def WP (mode : Nat) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) : CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') =>
      let L := labsP s'.soft
      if mode &&& 1 != 0 && !(L.all fun x => decide (s.g.bo ≤ x) || plB s.soft x) then Option.none else
      if mode &&& 2 != 0 && (L.any fun x => decide (x < s.g.bo)) then Option.none else
      if mode &&& 4 != 0 && (L.any fun x => decide (s.g.bo ≤ x)) then Option.none else
      some (nex, s')

def runP (mode : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS) :=
  RawStRunCheck.runG (WP mode) (fun _ _ => true) env snd

def atRecP (mode : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some x =>
      let y := WP mode (runP mode e snd Option.none d.nm) CGoalL.done [] (GenSf.ofGen gen0)
      some (y.isSome && (y.map (·.1.th)) == some x.1.th, RawStRunCheck.nsz d.nm.toNoun)

def tallyP (mode : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => atRecP mode (env g) snd g.d
  let bad := xs.filter fun x => !x.1
  (rs.length, xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

def allP (mode : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyP mode Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyP mode Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyP mode Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

#guard allP 0 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
#guard allP 1 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
-- not vacuous: an old `plain` / `last` there after a sub-run (`2`), a new one (`4`)
#guard allP 2 = [(257, 257, 35, [153, 153, 153]), (171, 171, 76, [425, 425, 425]), (55, 55, 18, [877, 893, 913])]
#guard allP 4 = [(257, 257, 35, [153, 153, 153]), (171, 171, 76, [425, 425, 425]), (55, 55, 18, [877, 893, 913])]

end Formalization.SkaModel.Raw.PLFrameCheck
