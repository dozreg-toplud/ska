import lemmas.Link.State.DireClosed

/-!
# The top from the link of `+poke` (track ST, run three, 2026-12-23)

**`fullTopL : WalkPreRest → WalkPreNRest → PokeLink → PokeOwed → SCOwed → Ska.Full`.**

`Assembly.PokeModel pk` is `∃ K P, K cor ∧ DireG pk K P ∧ ∀ cr, CorIn cr → K cr → PokeAt pk cr`
(`lemmas/Assembly.lean`).  **`hpm_of_poke`** is exactly that body at the poke of the top (`pkTop bridge a0P ..`),
with `K := KP` (the core reads as a state with the invariant of the top and `Total.CacheBells`) and
`P := HasCode` (the core reads as a state whose code table has the bell):

* `KP cor`: `kp_start` (`bridge_hd0`, `cacheBells_empty`);
* `DireG (pkTop ..) KP HasCode`: `direG_P` (`lemmas/Link/State/DireClosed.lean`), from `hW`, `hWN` and `SCOwed`;
* the link at the cores of `KP`: `hpm_of_links` (`lemmas/Link/State/PokeArm.lean`) with the domain `domP`
  (`lemmas/Link/State/PokeCrash.lean`), from `PokeLink` and `PokeOwed`; an equality of options on `%full` and
  `%fast`, one-way on `%dire`.

THE HYPOTHESES OF THIS TOP: `hW`, `hWN` (the walk: RN1) and `PokeLink` (the link of the arm `s2/poke`: PIL) are
owed.  `PokeOwed` (one field, `fastCrash`) is a theorem: `Top.pokeOwed` (`lemmas/Link/State/FastCrash.lean`).
`SCOwed` (two fields, `strClosedB` and `fastKeepsB`) is a theorem: `Top.scOwed` (`lemmas/Total/StrClosed.lean`).
The top is `Top.fullTopV : PokeLink → Ska.Full` (`fullTopF : WalkPreRest → WalkPreNRest → PokeLink → Ska.Full`
is its form with the two walk premises).  `direNoCode` is gone: the
`%dire` half of the pill link is one-way.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Total Formalization.Compiler Formalization.Pill
open Formalization.SkaModel.Frame

/-- **`hpm` FROM THE LINK OF `+poke` AND THE RECORDS `PokeOwed`, `SCOwed`** (theorems: `Top.pokeOwed`,
`Top.scOwed`): the body of `Assembly.PokeModel` at the poke of the top,
with `K := KP` and `P := HasCode`. -/
theorem hpm_of_poke (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hL : PokeLink) (O : PokeOwed)
    (hSC : SCOwed) :
    KP cor ∧ DireG (pkTop bridge a0P softSpotP foldP frozenP) KP HasCode ∧
      ∀ cr, CorIn cr → KP cr → PokeAt (pkTop bridge a0P softSpotP foldP frozenP) cr :=
  ⟨kp_start, direG_P hW hWN hSC, fun cr hc hK => hpm_of_links hL (domP hW hWN O) cr hc hK.inv⟩

/-- `Assembly.PokeModel` at the poke of the top. -/
theorem pokeModel_P (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hL : PokeLink) (O : PokeOwed)
    (hSC : SCOwed) : Assembly.PokeModel (pkTop bridge a0P softSpotP foldP frozenP) :=
  ⟨KP, HasCode, hpm_of_poke hW hWN hL O hSC⟩

/-- **`Ska.Full` from the link of `+poke`, the records `PokeOwed` and `SCOwed`, and the walk's two premises.**
Both records are theorems (`Top.pokeOwed`, `Top.scOwed`); the top is `Top.fullTopV : PokeLink → Ska.Full` (`fullTopF` is its form with the two walk premises)
(`lemmas/Link/State/FastCrash.lean`). -/
theorem fullTopL (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hL : PokeLink) (O : PokeOwed)
    (hSC : SCOwed) : Ska.Full :=
  fullTopP (pokeModel_P hW hWN hL O hSC) hW hWN

end Top
end SkaModel
end Formalization

#check @Formalization.SkaModel.Top.fullTopL
#print axioms Formalization.SkaModel.Top.hpm_of_poke
#print axioms Formalization.SkaModel.Top.fullTopL
