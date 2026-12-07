import checks.Ska.CoerceSoftVCheck
import checks.Ska.RawStRunCheck

/-! # The key clause of the soft map, EXECUTED at every sub-run of `runLCS2` (track C9d, TEST ONLY)

`DI` (`lemmas/Ska/DownParVRun.lean`) carries the key clause `SoftKey`: the head of every soft entry
reaches its key (`RFrom`).  Here it is asked of every sub-run of the run, before and after, on the
registered corpus of `RawStGenCheck.lean` (the three sets: 257, 171, 55).  `runK` is the text of
`runW` (`RawStRunCheck.lean`, the text of `runLCS2` with every recursive call wrapped) with the
wrapper `WK`; its clauses (a bit mask):
* `1`: the key clause (`RFrom` from the head to the key), before and after every sub-run;
* `2`: the weaker form "the head is the key or its block hops to the key", before and after;
* `4`: at `%6` on a `%next` goal (where `+fork` may fork the goal's tree), no soft head is an entry
  label of the goal's tree.
`allK 0` is the guard that the copy computes what `runLCS2` computes. -/

namespace Formalization.SkaModel.Raw.SoftKeyRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB)
open Formalization.SkaModel.Raw.CoerceSoftVCheck (reachL)
open Lazy

/-- The key clause: every soft entry's head reaches its key. -/
def keyB (s : GenSf TM) : Bool :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap s.g.blocks)
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (k, c) => (reachL a c.head).contains k

/-- The weaker form: the head is the key, or its block hops to the key. -/
def weakB (s : GenSf TM) : Bool :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap s.g.blocks)
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (k, c) => c.head == k ||
    match getB a c.head with
    | some b => match b.fin with
      | Termin.hop t => t.there == k
      | _ => false
    | Option.none => false

/-- No soft head is an entry label of `laz`. -/
def headEntB (s : GenSf TM) (laz : Lazy LS) : Bool :=
  let E := (entries laz).map (·.1)
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (_, c) => !(E.contains c.head)

def nsz : Noun → Nat
  | Noun.atom _ => 1
  | Noun.cell a b => nsz a + nsz b + 1

def WK (mode : Nat) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) : CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    if mode &&& 1 != 0 && !(keyB s) then Option.none else
    if mode &&& 2 != 0 && !(weakB s) then Option.none else
    if mode &&& 16 != 0 && !(Formalization.Compiler.TreapMap.tap s.soft).isEmpty then Option.none else
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') =>
      if mode &&& 1 != 0 && !(keyB s') then Option.none else
      if mode &&& 2 != 0 && !(weakB s') then Option.none else
      some (nex, s')

/-- The runner of this file: `RawStRunCheck.runG` at the wrapper `WK mode`, gated at `%6` on `%next` by modes
`4` (`headEntB`) and `8` (no soft entry while the tree has entries) (track C9f: one runner). -/
def runK (mode : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS) :=
  RawStRunCheck.runG (WK mode) (fun s laz => !(mode &&& 4 != 0 && !(headEntB s laz)) &&
    !(mode &&& 8 != 0 && !(Formalization.Compiler.TreapMap.tap s.soft).isEmpty && !(entries laz).isEmpty)) env snd


/-- At a record: `none` when the run does not return; else whether the wrapped run returns. -/
def atRecK (mode : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some x =>
      let y := WK mode (runK mode e snd Option.none d.nm) CGoalL.done [] (GenSf.ofGen gen0)
      some (y.isSome && (y.map (·.1.th)) == some x.1.th, nsz d.nm.toNoun)

/-- Per set: records, runs that return, runs whose wrapped run fails, the smallest failing sizes. -/
def tallyK (mode : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => atRecK mode (env g) snd g.d
  let bad := xs.filter fun x => !x.1
  (rs.length, xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

def allK (mode : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyK mode Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyK mode Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyK mode Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

#guard allK 0 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
#guard allK 1 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
#guard allK 2 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
#guard allK 4 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
-- not vacuous: the records with a sub-run that starts with a soft entry (`16`), and with a `%6` on a
-- `%next` goal whose tree has entries while the soft map has one (`8`)
#guard allK 16 = [(257, 257, 35, [153, 153, 153]), (171, 171, 76, [425, 425, 425]), (55, 55, 18, [877, 893, 913])]
#guard allK 8 = [(257, 257, 0, []), (171, 171, 28, [1247, 1247, 1279]), (55, 55, 7, [1319, 1319, 1335])]
-- the clauses can fail: a soft entry whose head neither is nor reaches its key
def scAt (h : Nat) : SoftCall := ⟨0, ⟨Sock.void, Noun.atom 0⟩, Option.none, Need.none, NeedOrd.none, h, h, h, 0, 0, Option.none, []⟩
def gBad : Comp.Gen TM := { (gen0 : Comp.Gen TM) with bo := 4, blocks := tmOf [(1, ⟨[], [], Termin.don 5⟩), (2, ⟨[], [], Termin.hop (jmp0 1)⟩)] }
def sBad : GenSf TM := ⟨gBad, HoonMap.put HoonMap.empty 2 (scAt 1)⟩
def sGood : GenSf TM := ⟨sBad.g, HoonMap.put HoonMap.empty 1 (scAt 2)⟩
#guard (keyB sBad, weakB sBad, keyB sGood, weakB sGood) = (false, false, true, true)

end Formalization.SkaModel.Raw.SoftKeyRunCheck
