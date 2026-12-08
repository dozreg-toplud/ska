import lemmas.Glue.SoftReadsData
import lemmas.Glue.SoftRebuildCheck
import lemmas.Glue.SoftReads

/-!
# F2's test `readsSelf` EXECUTED at every pessimized bell with a fall of the sets `pess0`, `pess` (track SR2)

`rebuildMink_of_readsSelf` (`Glue/SoftRebuild.lean`) gives F2 `RebuildMink` at a bell from the Bool
`readsSelf d np b`.  Here it is `#guard`ed at EVERY pessimized straight whose `+coerce-soft` makes tries
(a fall) in `softrun.py`'s sets `pess0` (sccfall's five pessimizing gates) and `pess` (seventeen
pessimizing gates that return; none of them has a try): the records of `Glue/SoftReadsData.lean`
(`sccreal.py --reads-lib` on the library of `softrun.py OUT --set pess0,pess --falls`, one record per
bell: its bell and the pessimized need `need-pessimized`, which is the need `c.need` of the raw
pessimized straight).  Five bells, all with one try, none dropping, none forced (S5's static test):
`readsSelf` is true at every depth `0 .. 5` on all five.  Cross-check: at `u4-8` and `u5-41` the bell
and the need are those of S6's dump decoded through the model's pessimized finish `finT`
(`SccLoop.PessCheck.bellNeed`).  Control: at the need that reads nothing it is false at every depth on
all five.  S5's static test agrees with the Lean `forcedS` at the plain need `need-new` (`np0`): false on
all five (no sock forces the plain need), so `f2Test` holds there by `readsSelf`.  `coverLe np np0` (the pessimized need widens the plain one only
where it reads, the decidable half of `rebuildMink_of_cover`) holds on all five.  About 1 s.
-/

namespace Formalization
namespace SkaModel
namespace Glue.ReadsCheck

open Nock Reads SccLoop.RealCheck

/-- The table of shared nodes of the records. -/
def tab : Array Noun := SccLoop.PessCheck.tabOf ReadsData.tabStr

/-- The bell and the pessimized need of a record, if they decode. -/
def recBellNeed (t : Array Noun) (r : ReadsData.ReadsRec) : Option (Bell × NeedOrd) :=
  match bellOf (SccLoop.PessCheck.nounOfT t r.bell), ordOf (nounOfStr r.np) with
  | some b, some np => some (b, np)
  | _, _ => none

/-- The plain need `np0` of a record. -/
def recNp0 (r : ReadsData.ReadsRec) : Option NeedOrd := ordOf (nounOfStr r.np0)

/-- The Lean `forcedS` at a record agrees with S5's `[%xforced ..]`. -/
def forcedOk (t : Array Noun) (r : ReadsData.ReadsRec) : Bool :=
  match recBellNeed t r, recNp0 r with
  | some (b, np), some np0 => some (forcedS np0 np b.less) == r.forced
  | _, _ => false

/-- The pessimized need widens the plain one only where it reads (`coverLe np np0`, the decidable half
of `rebuildMink_of_cover`). -/
def coverOk (t : Array Noun) (r : ReadsData.ReadsRec) : Bool :=
  match recBellNeed t r, recNp0 r with
  | some (_, np), some np0 => coverLe np np0
  | _, _ => false

/-- `readsSelf` at the depths `0 .. 5` of a record. -/
def readsAt (t : Array Noun) (r : ReadsData.ReadsRec) : Option (List Bool) :=
  (recBellNeed t r).map fun (b, np) => (List.range 6).map fun d => readsSelf d np b

#guard ReadsData.recs.map (·.cs) = ["u4-8", "u4-9", "u4-53", "u5-41", "u5-57"]
#guard ReadsData.recs.all fun r => r.tries == 1 && !r.drop && r.forced == some false
#guard ReadsData.recs.all fun r => readsAt tab r == some (List.replicate 6 true)

-- S5's static test is the Lean one, false on all five: F2 comes from `readsSelf`
#guard ReadsData.recs.all fun r => forcedOk tab r && r.forced == some false

-- F2's test `f2Test` (`rebuildMink_of_f2Test`) at every depth `0 .. 5`
#guard ReadsData.recs.all fun r => match recBellNeed tab r, recNp0 r with
  | some (b, np), some np0 => (List.range 6).all fun d => f2Test d np0 np b
  | _, _ => false

-- the first step of the link to the compiler's need: `coverLe` holds on all five
#guard ReadsData.recs.all fun r => coverOk tab r

-- the control: the need that reads nothing
#guard ReadsData.recs.all fun r => match recBellNeed tab r with
  | some (b, _) => !(List.range 6).any fun d => readsSelf d NeedOrd.none b
  | none => false

-- the bell and need of `u4-8`, `u5-41` are S6's, through the model's raw pessimized straight
#guard [ReadsData.r0, ReadsData.r3].map (recBellNeed tab) == SccLoop.PessFalls.falls.map SccLoop.PessCheck.bellNeed

#check @recBellNeed
#check @readsAt
#check @recNp0
#check @forcedOk
#check @coverOk

end Glue.ReadsCheck
end SkaModel
end Formalization
