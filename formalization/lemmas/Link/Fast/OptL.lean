import lemmas.Link.Fast.Opt
import lemmas.Link.Fast.FastL
import lemmas.Link.Gate.GateTop

/-!
# `Gate.OptL` from the link of `+optimize` on `Total.optimizeH` (track FAST, item 5)

`Gate.OptL` is the gate's callee link of `+optimize`: on the straight that `+compiled-mono` / `+compiled-nary`
returned in the compile step of a poke, where the model's `optArm passesH` returns `out`, the Nock of arm 2941 of
`optK` returns the noun of `out`.

* `OptCoreL`: the TEXT of track OPB's theorem to come, `Gate.optimize_core`
  (`lemmas/Link/Gate/OptNock.lean`, not in the common head when this file was written): the Nock of `+optimize`
  against `Total.optimizeH` at every fuel pair, on a straight whose blocks have `Opt.NoLti`.  OPB's theorem has
  the links of three optimizer arms in front (`h_mid` of `+remove-empty-middle`, `h_ali` of `+alias`, `h_tri` of
  `+trim-trace-hints`) until their owners close them.
* **`optL : OptCoreL → Gate.OptL`**: this track's side has no premise.  `OptOK` of the straight is
  `Fast.optOK_step` (from `InvXN` and the step returning), `Opt.NoLti` is `Fast.noLti_of_ok`, the fuel pair is
  `Fast.optArm_optimizeH`.
* `OptCoreOK`, `optL'`: the same from the link asked only of straights with `Total.OptOK` (weaker; what `optL`
  really uses).
* `fullTopC3`: `Gate.fullTopC` with `Fast.fastL` and `optL` put in: the top from the three links of `+ska-poke`,
  `+compiled-mono`, `+compiled-nary` and `OptCoreL`; `fullTopC3'`: the same from `OptCoreOK`, the text the top
  needs.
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

/-- **The link of `+optimize` at the pill's core, on `Total.optimizeH`**: the text of track OPB's
`Gate.optimize_core` (a theorem to come, with the links of `+remove-empty-middle`, `+alias`, `+trim-trace-hints` in
front until they close). -/
def OptCoreL : Prop :=
  ∀ (fuel sfuel : Nat) (s out : Straight TM), SkaModel.Opt.NoLti s.blocks → optimizeH fuel sfuel s = some out →
    nock (C Gate.optFol (C (Straight.toNoun s) Gate.optK)) Gate.optFol = some (Straight.toNoun out)

/-- **The same link asked only of a straight with the input invariant of `+optimize`** (`Total.OptOK`): the
weakest text that `optL` uses.  `OptCoreL` gives it (`optCoreOK_of`); if the link of an optimizer arm turns out to
need more of the blocks than `Opt.NoLti`, it is this text that the owner proves, and `optL'` stands. -/
def OptCoreOK : Prop :=
  ∀ (fuel sfuel : Nat) (s out : Straight TM), OptOK s → optimizeH fuel sfuel s = some out →
    nock (C Gate.optFol (C (Straight.toNoun s) Gate.optK)) Gate.optFol = some (Straight.toNoun out)

theorem optCoreOK_of (hC : OptCoreL) : OptCoreOK :=
  fun fuel sfuel s out hok h => hC fuel sfuel s out (noLti_of_ok hok) h

/-- **`Gate.OptL` from the link of `+optimize` on straights with `OptOK`.** -/
theorem optL' (hC : OptCoreOK) : Gate.OptL := by
  intro st _ hN b q hq m r hr out ho
  obtain ⟨fuel, sfuel, h⟩ := optArm_optimizeH ho
  exact hC fuel sfuel r.1 out (optOK_step hN hq m hr) h

/-- **`Gate.OptL` FROM THE LINK OF `+optimize` ON `Total.optimizeH`.**  The one hypothesis is OPB's theorem to
come (`Gate.optimize_core`, with its three arm premises `h_mid`, `h_ali`, `h_tri`); nothing else is owed: the
straight of the compile step has `OptOK` (so no block of it ends in `%lti`), and `optArm passesH` is `optimizeH`
at the fuel pair at which it returns. -/
theorem optL (hC : OptCoreL) : Gate.OptL := optL' (optCoreOK_of hC)

/-- **The top from the links that are left**: `Gate.fullTopC` with the `%fast` branch (`Fast.fastL`) and the
model side of `+optimize` (`optL`) paid. -/
theorem fullTopC3 (hS : Gate.SkaPokeL) (hM : Gate.MonoL) (hN : Gate.NaryL) (hC : OptCoreL) : Ska.Full :=
  Gate.fullTopC hS hM hN (optL hC) fastL

/-- **The top on the weaker text**: the link of `+optimize` asked only of straights with `Total.OptOK`.  This is
the text the top needs; `OptCoreL` (under `Opt.NoLti` alone) is one way to give it. -/
theorem fullTopC3' (hS : Gate.SkaPokeL) (hM : Gate.MonoL) (hN : Gate.NaryL) (hC : OptCoreOK) : Ska.Full :=
  Gate.fullTopC hS hM hN (optL' hC) fastL

end Fast
end Link
end Formalization

#print axioms Formalization.Link.Fast.optL'
#print axioms Formalization.Link.Fast.optL
#print axioms Formalization.Link.Fast.fullTopC3
#print axioms Formalization.Link.Fast.fullTopC3'
