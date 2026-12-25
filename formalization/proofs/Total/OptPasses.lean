import proofs.Sound.Optimizer.OptSwitch
import proofs.Total.OptKeysT
import proofs.Total.PokeFuel
import proofs.Total.OptPick
import proofs.Sound.Optimizer.OptAliasModel
import proofs.Sound.Optimizer.OptTrimGuard

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The passes of the Hoon's `+optimize`, as a `Passes` value

`Opt.Passes` (`proofs/Sound/Optimizer/OptDriver.lean`) is the three passes that the model of the driver `+optimize-once` and
`+optimize` takes as parameters.  The models of the three: `aliasM` (`proofs/Sound/Optimizer/OptAliasModel.lean`),
`trimGuard` (`proofs/Sound/Optimizer/OptTrimGuard.lean`: `trimTraceHints` of `proofs/Sound/Optimizer/OptTrim.lean` behind the check of the
bracket, as in the Hoon), and `switchChains` (`proofs/Sound/Optimizer/OptSwitch.lean`).


* `passesH sfuel`: the three on treaps (`TM`), with the keys of `+rep:by` (`OptKeysT.lean`).  `+alias` picks with
  `pickH` (`OptPick.lean`): the `+mor`-first member of the list, which is the root of the set's treap, what the
  Hoon takes as `n.res` and `n.intersect` (the head of the model's list differs from the Hoon on a set of two).  `sfuel` is the fuel of the recursions of `+switch-chains`.
* `optimizeH fuel sfuel`: the model of `+optimize` with these passes, `Opt.optimizeF`.

-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **The passes of the Hoon's `+optimize`** on treaps. -/
def passesH (sfuel : Nat) : Opt.Passes TM :=
  ⟨Opt.aliasM pickH, Opt.trimGuard, Opt.switchChains sfuel⟩

/-- **`+optimize`** with the Hoon's passes, at a fuel of the driver and a fuel of `+switch-chains`. -/
def optimizeH (fuel sfuel : Nat) (s : Straight TM) : Option (Straight TM) :=
  Opt.optimizeF fuel (passesH sfuel) s

end Formalization.SkaModel.Total
