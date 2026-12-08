import lemmas.Glue.SoftReadsData
import lemmas.Glue.SoftRebuildCheck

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
all five.  About 1 s.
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

/-- `readsSelf` at the depths `0 .. 5` of a record. -/
def readsAt (t : Array Noun) (r : ReadsData.ReadsRec) : Option (List Bool) :=
  (recBellNeed t r).map fun (b, np) => (List.range 6).map fun d => readsSelf d np b

#guard ReadsData.recs.map (·.cs) = ["u4-8", "u4-9", "u4-53", "u5-41", "u5-57"]
#guard ReadsData.recs.all fun r => r.tries == 1 && !r.drop && r.forced == some false
#guard ReadsData.recs.all fun r => readsAt tab r == some (List.replicate 6 true)

-- the control: the need that reads nothing
#guard ReadsData.recs.all fun r => match recBellNeed tab r with
  | some (b, _) => !(List.range 6).any fun d => readsSelf d NeedOrd.none b
  | none => false

-- the bell and need of `u4-8`, `u5-41` are S6's, through the model's raw pessimized straight
#guard [ReadsData.r0, ReadsData.r3].map (recBellNeed tab) == SccLoop.PessFalls.falls.map SccLoop.PessCheck.bellNeed

#check @recBellNeed
#check @readsAt

end Glue.ReadsCheck
end SkaModel
end Formalization
