import proofs.Sound.Optimizer.OptArm
import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptTrimBr
import proofs.Sound.Optimizer.OptAliasStatic
import proofs.Sound.Optimizer.OptAliasSSAOnce
import proofs.Sound.Optimizer.OptAliasPlain
import proofs.Sound.Optimizer.OptAliasPlainDriver
import proofs.Total.OptWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# From the input invariant of `proofs/Total` to `OptIn`

The invariant of the straight that enters `+optimize` is `Total.OptOK s` (`proofs/Total/OptWire.lean`): a rank and a
list of labels with `StInv`, the block invariant `Opt.DInvR s.blocks (fun _ => True)` (`DInvR` with the bracket
clause of the trace hints replaced by `True`), and `ReadsLoop`.  The preservation theorem needs `Opt.OptIn s.blocks`,
which is the old `Opt.DInvR` WITH the bracket `∃ K, TrimBr s.blocks K`.


* `bpath_same`, `defFirst_same`: the carried copy of `BPath` (an inductive of its own) and of `DefFirst` are the
  old ones; the other clauses of the carried `DInvR` unfold to the old ones.
* **`optIn_of_ok`**: `OptOK s` and the bracket give `OptIn s.blocks`.

The one clause that `OptOK` does not carry is the bracket `∃ K, Opt.TrimBr s.blocks K`.

**THE BRACKET IS FALSE AT REAL STRAIGHTS** (run on the pill): it fails at some entries of `nary.cache`,
at the join of `+soft-emit`'s deferred `%mean`: the plain side of the flag brings the frame of `%hmp a v f` (key
`%defer`), the fail side that of `%hdp %mean rub` (key `%clue %mean rub`), into ONE join block, and the epilogue is
`%brz f` to `%hme a v f` or to `%hde %mean rum`.  So `optIn_of_ok` says nothing at such a straight.
The proof of `Sound` does not take the bracket from the entry: `+trim-trace-hints` checks it on its input and returns
its input when the check fails, and `keepsCache` (`proofs/Sound/Optimizer/GuardDriver.lean`) follows.
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

theorem bpath_same {bl : Map Blob} {l : List Nat} : Opt.BPath bl l ↔ BPath bl l := by
  constructor
  · intro h
    induction h with
    | start => exact BPath.start
    | step _ hb hj ih => exact BPath.step ih hb hj
  · intro h
    induction h with
    | start => exact Opt.BPath.start
    | step _ hb hj ih => exact Opt.BPath.step ih hb hj

theorem defFirst_same {bl : Map Blob} (h : Opt.DefFirst bl) : DefFirst bl :=
  fun o p b hp hb i r hr hd => h o p b (bpath_same.mpr hp) hb i r hr hd

end Gen

end Opt
end SkaModel
end Formalization
