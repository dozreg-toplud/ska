import lemmas.Glue.Assemble13
import lemmas.Compiler.PokeLinkDifJu

/-!
# `PokeOther13` with its `%fast` case proved (track P, README Gaps 23)

`pokeOther13_of_fast`: the leaf `PokeOther13` (P) from its `%dire` and `%jets` cases alone,
for every `Ar` whose `fastPoke` is the model `fastPokeP` (the route's `Route14.fastPoke`), at
the reached states of P's `PGood9` that have the two facts `FastGates` (the rolled and the old
`core` jugs of sets, `+cole-match`; open): the `%fast` case is `pokeOther_fast`
(`PokeLinkDifJu.lean`), the pill's
branch linked by Hoon path.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.PokeM FinMap

/-- **`PokeOther13` from its `%dire` and `%jets` cases** and the `%fast` case proved. -/
theorem pokeOther13_of_fast {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    {Cls : Straight (TreapMap mugF) → Prop} (hF : Ar.fastPoke = fastPokeP)
    (hG : ∀ cr, PokeReach cr → ∃ st, PGood9 Cls st ∧ enc flagsOf st = cr)
    (hO : ∀ st : PSt, PokeReach (enc flagsOf st) → FastGates flagsOf st)
    (hN : ∀ cr, CorIn cr → ∀ ov : Ovum, ¬ Ska.Hot ov.toNoun → (∀ s f, ov ≠ Ovum.full s f) →
      (∀ rs p, ov ≠ Ovum.fast rs p) →
      pokeN cr ov.toNoun = (liftPoke (enc flagsOf) (pokeS Ar) cr ov).map fun r => C r.1.toNoun r.2) :
    PokeOther13 Ar := by
  intro cr hc ov hh hf
  by_cases e : ∃ rs p, ov = Ovum.fast rs p
  · obtain ⟨rs, p, rfl⟩ := e
    exact pokeOther_fast hF hG hO cr hc rs p
  · exact hN cr hc ov hh hf fun rs p h => e ⟨rs, p, h⟩

end Compiler
end Formalization
