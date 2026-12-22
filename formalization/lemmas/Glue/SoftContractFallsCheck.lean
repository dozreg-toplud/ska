import lemmas.Glue.SoftContractFallsData
import lemmas.Glue.SoftContractPessCheck
import lemmas.Ska.OptDriver
import lemmas.Ska.OptAliasModel
import lemmas.Ska.OptSwitch
import lemmas.Ska.OptTrim
import lemmas.Compiler.OptLinkBase

/-!
# The `softPess` defect on real compiled code (track S6, aim 0)

Track S5 found by test (`tools/hoon/softrun.py --set pess0`) two hint-free pessimized straights whose
fall of `+coerce-soft` is LIVE and taken with `+mink` ending: the gates `u4-8` (bell `0x5a2.ae96`) and
`u5-41` (`0x4409.0a57`).  Here the same on the compiler's own compiles (`Glue/SoftContractFallsData.lean`,
dumped by `sccreal.py OUT --pess --falls`), `#guard`ed:

* the model's pessimized finish `finT` is the compiler's straight block for block (`pesOk`, `csOk`), and
  the plain finish has `need-new` (`plainNeed`);
* S4's `fallOf` holds: a subject of the bell's sock built along the pessimized need (leaves `0`, at
  `u5-41` also `1`) fits the sock, the plain straight cannot split it, and the pessimized straight's run
  on its split is exactly the oracle's answer to the bell by subject on it (a mark under an oracle that
  answers only that call, nothing under the empty oracle); so is the OPTIMIZED straight's run
  (`optE`: `Opt.optimizeF 150` with `+alias` picking the first of a list, as `checks/Glue/EntryPathCheck`
  runs it; the pill's pick `Ana.pickR FinMap` is not computable here);
* `+mink` ends on that subject (a crash, `%2`) with fuel `11` at `u4-8` and `5` at `u5-41`, and not with
  one less.

So at the least fuel S4's `not_contractFwd_of_selfCall` applies (given the run is the oracle's answer
under EVERY oracle, which the two oracles here test): the old `BellContract`, hence the old
`LinkedLeft.softPess`, is false at these reachable tables.  The lib is `libRow` (no jets), as in S4. -/

namespace Formalization
namespace SkaModel
namespace SccLoop.PessCheck

open Nock Comp RealData RealCheck

/-- The optimizer as `checks/Glue/EntryPathCheck` runs it (the `+alias` pick: the head of the list). -/
def optE (c : Straight (Compiler.TreapMap Hoon.mugF)) : Option (Straight (Compiler.TreapMap Hoon.mugF)) :=
  Opt.optimizeF 150 ⟨Opt.aliasM (fun l => l.headD 0), Opt.trimTraceHints, Opt.switchChains 150⟩ c

/-- Does `+mink` end (crash) on the subject of `fallOf p fill` with fuel `n`? `none`: it does not
end; `some true`: it ends with `%2`. -/
def fallCrash (p : PessData.PessRec) (fill : Noun) (n : Nat) : Option Bool :=
  match decode p.d, bellOf (nounOfStr p.c.bell), ordOf (nounOfStr p.c.np) with
  | some d, some b, some np =>
    (minkF libRow (A 0) n [] (mkSub fill d.cape d.data np) b.fol).map fun
      | Tone.two _ => true
      | _ => false
  | _, _, _ => some false

#guard PessFalls.falls.map (·.d.cs) = ["u4-8", "u5-41"]
#guard PessFalls.falls.map (fun p => Hoon.mugF (nounOfStr p.c.bell)) = [0x5a2ae96, 0x44090a57]
#guard PessFalls.falls.all fun p => csOk #[] p.c == 0 && pesOk p == 0 && plainNeed p

#guard fallOf PessFalls.up0 (A 0)
#guard fallOf PessFalls.up1 (A 0) && fallOf PessFalls.up1 (A 1)
#guard fallOf PessFalls.up0 (A 0) optE
#guard fallOf PessFalls.up1 (A 0) optE && fallOf PessFalls.up1 (A 1) optE

#guard fallCrash PessFalls.up0 (A 0) 11 == some true && fallCrash PessFalls.up0 (A 0) 10 == none
#guard fallCrash PessFalls.up1 (A 0) 5 == some true && fallCrash PessFalls.up1 (A 0) 4 == none
#guard fallCrash PessFalls.up1 (A 1) 5 == some true && fallCrash PessFalls.up1 (A 1) 4 == none

end SccLoop.PessCheck
end SkaModel
end Formalization
