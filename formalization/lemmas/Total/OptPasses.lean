import lemmas.Total.OptSwitchT
import lemmas.Total.OptKeysT
import lemmas.Total.PokeFuel
import lemmas.Total.OptPick
import lemmas.Ska.OptAliasModel
import lemmas.Ska.OptTrimGuard

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The passes of the Hoon's `+optimize`, as a `Passes` value on this head (track TOT, run seventeen, task 3)

`Opt.Passes` (`lemmas/Ska/OptDriver.lean`) is the three passes that the model of the driver `+optimize-once` and
`+optimize` takes as parameters.  The models of the three exist: `aliasM` (`lemmas/Ska/OptAliasModel.lean`, builds),
`trimGuard` (`lemmas/Ska/OptTrimGuard.lean`: `trimTraceHints` of `lemmas/Ska/OptTrim.lean` behind the check of the
bracket, the Hoon since the eighth round, 2026-12-23), and `switchChains` (carried, `OptSwitchT.lean`).

* `passesH sfuel`: the three on treaps (`TM`), with the keys of `+rep:by` (`OptKeysT.lean`).  `+alias` picks with
  `pickH` (`OptPick.lean`): the `+mor`-first member of the list, which is the root of the set's treap, what the
  Hoon takes as `n.res` and `n.intersect` (since run thirty; before, the head of the model's list, which differs
  from the Hoon on a set of two: `AuditOptPick.lean`).  `sfuel` is the fuel of the recursions of `+switch-chains`.
* `optimizeH fuel sfuel`: the model of `+optimize` (Hoon 9714) with these passes, `Opt.optimizeF`.

EXECUTED against the real `+optimize` (the product of the literal `%full` poke of the unedited library, rows D7 of
the report); nothing is proved about the passes here: (OPT-IN) of `PokeFuel.lean` at `passesH` stays open.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **The passes of the Hoon's `+optimize`** on treaps. -/
def passesH (sfuel : Nat) : Opt.Passes TM :=
  ⟨Opt.aliasM pickH, Opt.trimGuard, TotOpt.Opt.switchChains sfuel⟩

/-- **`+optimize`** (Hoon 9714) with the Hoon's passes, at a fuel of the driver and a fuel of `+switch-chains`. -/
def optimizeH (fuel sfuel : Nat) (s : Straight TM) : Option (Straight TM) :=
  Opt.optimizeF fuel (passesH sfuel) s

end Formalization.SkaModel.Total
