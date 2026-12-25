import proofs.Link.Poke.Opt
import proofs.Link.Poke.GateLink

/-!
# The link of `+optimize`, from the same link asked only of valid input

`OptimizeLink` (`proofs/Link/Poke/GateLink.lean`) is the link of `+optimize` as the gate of `+poke` needs
it.  It speaks about the straight that `+compiled-mono` or `+compiled-nary` returned in the compile step of a
poke: where the model `optArm passesH` of `+optimize` returns `out` on that straight, the Nock of the arm (arm
2941 of the pill's core `optimizeContext`) returns the noun of `out`.

This file reduces it to a statement that names no poke:

* `OptimizeLinkOnValidInput` is the link of `+optimize` against the model function `Total.optimizeH`, at every
  pair of fuels, asked only of a straight that has the input invariant of `+optimize` (`Total.OptOK`).
* `optimizeLink_of_valid_input : OptimizeLinkOnValidInput → OptimizeLink`.  The straight of the compile
  step has `OptOK` by `optOK_step` (from the invariant `InvXN` of the state), and `optArm passesH` is
  `optimizeH` at some pair of fuels by `optArm_optimizeH`.

`OptimizeLinkOnValidInput` itself is the theorem `optimizeLinkOnValidInput` of
`proofs/Link/Poke/OptNock.lean`, which imports this file, and `optimizeLink` there is the closed link.
-/

namespace Formalization
namespace Link
namespace Fast

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Total
open Formalization.Tarjan Formalization.Hoon

/-- **The link of `+optimize` at the pill's core, asked only of a straight with the input invariant of
`+optimize`** (`Total.OptOK`): where the model function `optimizeH` returns `out`, the Nock of the arm returns
the noun of `out`. -/
def _root_.Formalization.Link.OptimizeLinkOnValidInput : Prop :=
  ∀ (fuel sfuel : Nat) (s out : Straight TM), OptOK s → optimizeH fuel sfuel s = some out →
    nock (C Gate.optFol (C (Straight.toNoun s) Gate.optimizeContext)) Gate.optFol = some (Straight.toNoun out)

/-- **`OptimizeLink` from the link of `+optimize` on straights with `OptOK`.** -/
theorem _root_.Formalization.Link.optimizeLink_of_valid_input (hC : OptimizeLinkOnValidInput) : OptimizeLink := by
  intro st _ hN b q hq m r hr out ho
  obtain ⟨fuel, sfuel, h⟩ := optArm_optimizeH ho
  exact hC fuel sfuel r.1 out (optOK_step hN hq m hr) h

end Fast
end Link
end Formalization
