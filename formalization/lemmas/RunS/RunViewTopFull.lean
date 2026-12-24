import lemmas.RunS.RunViewTopWalk
import lemmas.Link.State.FastCrash

/-!
# The top of the view pass, behind the scaffold (track V, run six, 2026-12-24)

IT IS A STAGING FILE AND NOT THE TOP.  The top is `Top.fullTopF : WalkPreRest → WalkPreNRest → PokeLink →
Ska.Full` (`lemmas/Link/State/FastCrash.lean`), and it stays so until `VwTodo` has no field.  This leaf shows
what the last step of the view pass is: with the two premises of the walk paid behind `hT : VwTodo`
(`RunViewTopWalk.lean`), `Ska.Full` follows from `PokeLink` alone.  When the scaffold is empty, the theorem moves
beside `fullTopF` with `⟨⟩` in the place of `hT` (`fullTopV : PokeLink → Ska.Full`), and this file is deleted.
It is imported by no file.
-/

namespace Formalization.SkaModel.Top

open Formalization.SkaModel.Total Formalization.Compiler Formalization.Pill

/-- **`Ska.Full` from the link of `+poke`, behind the scaffold of the view pass.**  NOT THE TOP: a hypothesis
`VwTodo` that is false as long as the scaffold has a field. -/
theorem fullTop_vw (hT : Total.VwTodo) (hL : PokeLink) : Ska.Full :=
  fullTopF (Total.walkPreRest_vw hT) (Total.walkPreNRest_vw hT) hL

end Formalization.SkaModel.Top

#print axioms Formalization.SkaModel.Top.fullTop_vw
