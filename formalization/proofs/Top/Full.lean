import proofs.Top.FromPokeModel
import proofs.Total.WalkGivesOptimizerInput
import proofs.Total.StrClosed
import proofs.Link.State.FastCrash
import proofs.Link.State.PokeLinkAtRings
import proofs.Link.Analysis.SkaPokeLinkProved
import proofs.Link.Mono.CompiledLinksProved
import proofs.Link.Poke.OptNock
import proofs.Link.Poke.FastBranchLink

/-!
# The final theorem: `ska_full : Ska.Full`

`Ska.Full` is the statement of `core/Statement.lean`.  This file proves it in three steps, and every step is
one application of theorems of other files.  `proofs/Top/README.md` follows the three steps line by line.

1. `full_of_pokeModel`.  The assembly (`proofs/Top/Assembly.lean`) derives `Ska.Full` from a record of eight
   premises, `Assembly.Premises`.  `premises_of_pokeModel` (`proofs/Top/FromPokeModel.lean`) proves seven of
   them for the model of the poke that the proof uses.  So `Ska.Full` follows from the eighth,
   `Assembly.PokeModel`: the Nock of the pill's `+poke` computes that model at every core with an invariant
   that the pokes keep.
2. `full_of_pokeLink`.  `Assembly.PokeModel` follows from the link of `+poke`, `PokeLinkAtRings`
   (`proofs/Link/State/PokeLinkAtRings.lean`).  A link is a theorem of this form: the Nock of an arm of the
   pill, run on the nouns of typed arguments, returns the noun of what the arm's model function returns.
   The invariant is `CoreInvariant` (`proofs/Link/State/ColeRingPoke.lean`).
3. `ska_full`.  The link of `+poke` follows from the links of the five things that the Hoon of `+poke` calls:
   `+ska-poke`, `+compiled-mono`, `+compiled-nary`, `+optimize`, and the `%fast` branch.
-/

namespace Formalization.Top

open Formalization.SkaModel Formalization.SkaModel.Top Formalization.SkaModel.Frame
open Formalization.Link Formalization.Link.Ring

/-- **`Ska.Full` from a proof that the Nock of the pill's `+poke` computes the model of the poke.**  The model
is `modelPoke` at the bridge `bridge` and at the four constants of the pill.  A bridge is a reading of the
compiler's inner core as a state of the model, with the way back (`proofs/Link/State/Bridge.lean`).
`bridge_hd0` says that the bridge reads the core that the pill builds as the empty state. -/
theorem full_of_pokeModel (hpm : Assembly.PokeModel (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen)) :
    Ska.Full :=
  Assembly.full_of_premises
    (premises_of_pokeModel bridge pillArms pillSoftSpot bridge_hd0 hpm
      Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput)
    Assembly.cueLink

/-- **`Ska.Full` from the link of `+poke`.**  The five parts of `Assembly.PokeModel` are, in this order: the
invariant of the cores (`CoreInvariant`), the property "the bell has code" of a core and a bell (`HasCode`), the
invariant at the core that the pill builds (`coreInvariant_start`), the laws that let the interpreter send a
`%dire` only where the model returns (`direG_PR`), and the link at every core with the invariant
(`hpm_of_links_coreR`).  Where the model returns nothing on a `%full` or a `%fast`, the Nock of `+poke` does not
return either (`pokeCrashes`). -/
theorem full_of_pokeLink (hL : PokeLinkAtRings) : Ska.Full :=
  full_of_pokeModel
    ⟨CoreInvariant, HasCode, coreInvariant_start,
      direG_PR Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput returnedCallsReached,
      hpm_of_links_coreR hL
        (domP Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput pokeCrashes)⟩

end Formalization.Top

namespace Formalization

open Formalization.Top Formalization.Link

/-- **`Ska.Full`, with no hypothesis.** -/
theorem ska_full : Ska.Full :=
  full_of_pokeLink
    (pokeLinkAtRings_of_callee_links skaPokeLink compiledMonoLinkAtRings compiledNaryLinkAtRings
      optimizeLink fastBranchLink)

end Formalization

#print axioms Formalization.ska_full
