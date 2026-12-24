import lemmas.Link.State.ColeRing
import lemmas.Link.Drv.MemRun
import lemmas.Link.Drv.SoftRingDef
import lemmas.Link.Drv.SoftRingRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The ring of a soft call (track DRV, runs eight and nine, 2026-12-24)

`+soft-emit` (Hoon 5437) copies the ring `u.rin.s` of a soft call into `%jsf` / `%caf` / `%csf`; the model writes
`ringOfNoun` of it (`jumpOpR`, `callOpR`).  `SoftCall.rin : Option Noun` is a raw noun, so the two agree only
where the noun is the noun of a ring (helper k32's reading: the committed premise `h_se` of `+soft-done` is false
at a soft call whose `rin` is not one).

* **`SoftRing g`** (`SoftRingDef.lean`, a file that imports the model only): every soft call of `soft.gen` of kind
  `%call` or `%tail` has a `rin` that is the noun of a ring.  At kind 2 (the deferred `%mean`) nothing is asked:
  `+soft-emit` does not read `rin` there (the model's `softEmitMean` takes none; Hoon: the `%mean` branch ends
  before "the call of the subject version").  `sofp.gen` holds soft PARTS (`[o node pre]`) and `sofs.gen` a set of
  ids: neither holds a ring.
* `softRing_fresh`, `SoftRing.congr`, `softRing_of_rin` (`SoftRingDef.lean`); here `softRing_of_cole`: the same at
  `rg := Treap.get cole` with `ColeRing` of `lemmas/Link/State/ColeRing.lean`.

Where a `rin` comes from is a THEOREM since run nine: the walk `SR.runLCS2_softQ` (`lemmas/Run/SoftRingWalk.lean`:
the soft run keeps "every entry is of kind 2 or holds `env.ring` of its bell"; the writers of `soft.gen` are
`softNew` at four sites, `softAsk`, `softBond`), `SR.coerceLazyLS_softQ`, and the forms for the member step in
`SoftRingRun.lean` (`softRing_done`, `softRing_finish`: the gen that `+soft-done` gets has `SoftRing` when the
rings of the environment are nouns of rings). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- `SoftRing` from the rings of the bells, at `call.cole.jets` with `ColeRing`. -/
theorem softRing_of_cole {cole : FinMap Bell Noun} (hc : ColeRing cole) {g : GenSf TM}
    (h : ∀ k c, HoonMap.get g.soft k = some c → c.kin = 2 ∨ c.rin = Treap.get cole c.b) : SoftRing g :=
  softRing_of_rin (rg := fun b => Treap.get cole b) hc h

end Formalization.Link

#print axioms Formalization.Link.softRing_of_cole
