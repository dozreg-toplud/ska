import lemmas.Glue.SoftContractFallCheck
import lemmas.Glue.SoftRebuild

/-!
# F2 by the reads analysis on the two live falls (track SR1)

`rebuildMink_of_readsSelf` (`Glue/SoftRebuild.lean`) gives F2 `RebuildMink` at a bell from the Bool
`readsSelf d np b`: the reads analysis of the bell's formula, on two subjects of its sock that agree
where the pessimized need `np` reads, with the bell's own call as its table, gives one product.  Here it
is `#guard`ed on the two live falls of real code, `u4-8` and `u5-41` (`Glue/SoftContractFallsData.lean`),
at the need of the RAW pessimized straight (`finT`, decoded as `Glue/SoftContractFallCheck.lean` does):
true at every depth `0 .. 5` (SR1: from depth `1` resp. `2`, false at `0`: the call of the context's arm
was analysed inline; since track SR2 a call that the table and the inline analysis do not answer gives
the same result on the same subject, `callT`).  Control: at the need that reads nothing (`NeedOrd.none`) it is
false at every depth on both (the formula reads its sample), so the test is not vacuous.  About 1 s.
-/

namespace Formalization
namespace SkaModel
namespace SccLoop.PessCheck

open Nock Glue.Reads

/-- The bell and the pessimized need of the fall compile `p`, if they decode. -/
def bellNeed (p : PessData.PessRec) : Option (Bell × NeedOrd) :=
  (fallParts p (A 0)).map fun (b, _, _, c, _, _) => (b, c.need)

/-- `readsSelf` at the depths `0 .. 5` of the fall compile `p`, at its pessimized need. -/
def readsAt (p : PessData.PessRec) : Option (List Bool) :=
  (bellNeed p).map fun (b, np) => (List.range 6).map fun d => readsSelf d np b

#guard PessFalls.falls.map readsAt =
  [some [true, true, true, true, true, true], some [true, true, true, true, true, true]]

-- The control: the need that reads nothing.
#guard PessFalls.falls.all fun p => match bellNeed p with
  | some (b, _) => !(List.range 6).any fun d => readsSelf d NeedOrd.none b
  | none => false

end SccLoop.PessCheck
end SkaModel
end Formalization
