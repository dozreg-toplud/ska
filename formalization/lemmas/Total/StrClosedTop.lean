import lemmas.Link.State.PokeTop
import lemmas.Total.StrClosed

/-!
# The top without `SCOwed` (track SC, 2026-12-23)

`Top.fullTopL : WalkPreRest → WalkPreNRest → PokeLink → PokeOwed → SCOwed → Ska.Full`
(`lemmas/Link/State/PokeTop.lean`) at `Top.scOwed` (`lemmas/Total/StrClosed.lean`):

**`fullTopS : WalkPreRest → WalkPreNRest → PokeLink → PokeOwed → Ska.Full`.**

`PokeOwed` is a theorem: `Top.pokeOwed` (`lemmas/Link/State/FastCrash.lean`); the top is `Top.fullTopV : PokeLink → Ska.Full` (`fullTopF` is its form with the two walk premises).
-/

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Total Formalization.Compiler Formalization.Pill
open Formalization.SkaModel.Frame

/-- **`Ska.Full` from the link of `+poke`, `PokeOwed`, and the walk's two premises**: `fullTopL` with what track SC
owed proved. -/
theorem fullTopS (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hL : PokeLink) (O : PokeOwed) : Ska.Full :=
  fullTopL hW hWN hL O scOwed

end Top
end SkaModel
end Formalization

#check @Formalization.SkaModel.Top.fullTopS
#print axioms Formalization.SkaModel.Top.fullTopS
