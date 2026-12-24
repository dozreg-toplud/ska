import lemmas.Compiler.AnaRestTop
import lemmas.Compiler.AnaBakeFinal

/-!
# (SP-REST) is paid (tracks ANA and BAKE, 2026-12-24)

`AnaRestTop.lean` proves `spRestPays_of_bake : BakePays → Top.SpRestPays`, where `BakePays` is the statement of
track BAKE's `bakeLinkAt` (`AnaBakeFinal.lean`).  Here the two meet:

* `bakePays : BakePays` (BAKE's `bakeLinkAt`; its `bakeE` is `pokeE`);
* **`spRestPays : Top.SpRestPays`**: the one-way link of the baking half `spRest` of `+ska-poke` (Hoon 1832 to
  1935) against the model's scan `scanX`, under `JugOK pend`, `OkX st`, `InvP st`;
* **`skaPokeL_paid : Gate.SkaPokeL`** (with `Top.skaPokeL_rest`);
* **`fullTopF : Link.MonoTrapL → Link.NaryBodyL → Link.Fast.OptCoreOK → Ska.Full`**: the top, with no hypothesis
  on `+ska-poke`.
-/

namespace Formalization
namespace Compiler
namespace AnaR

open SkaModel SkaModel.Top

/-- (BAKE) is paid: track BAKE's `bakeLinkAt`. -/
theorem bakePays : BakePays :=
  fun st pend sub f₁ f₂ codeN callsN seekN n gr ra hinv hgr hra =>
    bakeLinkAt st pend sub f₁ f₂ codeN callsN seekN n gr ra hinv hgr hra

/-- **(SP-REST) is paid.** -/
theorem spRestPays : SpRestPays := spRestPays_of_bake bakePays

/-- **`Gate.SkaPokeL`**, the link of `+ska-poke` in the form of the gate of `+poke`, with no hypothesis. -/
theorem skaPokeL_paid : Formalization.Link.Gate.SkaPokeL := skaPokeL_rest spRestPays

/-- **The top with no hypothesis on `+ska-poke`.** -/
theorem fullTopF (hT : Formalization.Link.MonoTrapL) (hN : Formalization.Link.NaryBodyL)
    (hC : Formalization.Link.Fast.OptCoreOK) : Formalization.Ska.Full :=
  fullTopE spRestPays hT hN hC

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.bakePays
#print axioms Formalization.Compiler.AnaR.spRestPays
#print axioms Formalization.Compiler.AnaR.skaPokeL_paid
#print axioms Formalization.Compiler.AnaR.fullTopF
