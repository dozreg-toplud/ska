import lemmas.Glue.Assemble14
import lemmas.Compiler.PokeLinkDifJu

/-!
# `PokeOther13` with its `%fast` case proved (track P, README Gaps 23)

`pokeOther13_of_fast`: the leaf `PokeOther13` (P) from its `%dire` and `%jets` cases alone
(`PokeDireJets`, open), for every `Ar` whose `fastPoke` is the model `fastPokeP` (the route's
`Route14.fastPoke`), at the reached states of P's `PGood9` whose regs have `RegCore` (open
there: a field of the chain to come), and the `+cole-match` shape `CmShape` (open): the `%fast` case is
`pokeOther_fast` (`PokeLinkDifJu.lean`), the pill's branch linked by Hoon path.

`pokeModel_of_fast`: the poke leaf `PokeLeaves17.model` (`Assembly.PokeModel` of the pill's
poke) from its `%full` part (K), the route, `PGood9` and `RegCore` at the reached cores,
`CmShape` and `PokeDireJets`, through `pokeOther13_of_fast` and `pokeModel_of_fullOther`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.PokeM FinMap

/-- **Leaf (P): the `%dire` and `%jets` cases of `PokeOther13`**: every poke other than `%full`
and `%fast` is the model's on every `CorIn` core. -/
def PokeDireJets (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)) : Prop :=
  ∀ cr, CorIn cr → ∀ ov : Ovum, ¬ Ska.Hot ov.toNoun → (∀ s f, ov ≠ Ovum.full s f) →
    (∀ rs p, ov ≠ Ovum.fast rs p) →
    pokeN cr ov.toNoun = (liftPoke (enc flagsOf) (pokeS Ar) cr ov).map fun r => C r.1.toNoun r.2

/-- **`PokeOther13` from its `%dire` and `%jets` cases** and the `%fast` case proved. -/
theorem pokeOther13_of_fast {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    {Cls : Straight (TreapMap mugF) → Prop} (hF : Ar.fastPoke = fastPokeP)
    (hG : ∀ cr, PokeReach cr → ∃ st, PGood9 Cls st ∧ enc flagsOf st = cr)
    (hC : ∀ st : PSt, PokeReach (enc flagsOf st) → RegCore (regOfP st.jets)) (hM : CmShape)
    (hN : PokeDireJets Ar) : PokeOther13 Ar := by
  intro cr hc ov hh hf
  by_cases e : ∃ rs p, ov = Ovum.fast rs p
  · obtain ⟨rs, p, rfl⟩ := e
    exact pokeOther_fast hF hG hC hM cr hc rs p
  · exact hN cr hc ov hh hf fun rs p h => e ⟨rs, p, h⟩

end Compiler

namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

/-- **The poke leaf `PokeLeaves17.model` with `%fast` proved**: from its `%full` part (K), the
route (its `fastPoke`), `PGood9` and `RegCore` at the reached cores, `CmShape` and
`PokeDireJets` (P, open). -/
theorem pokeModel_of_fast {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hF : ∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2)
    (hG : ∀ cr, PokeReach cr → ∃ st, PGood9 OptTotal st ∧ enc flagsOf st = cr)
    (hC : ∀ st : PSt, PokeReach (enc flagsOf st) → RegCore (regOfP st.jets)) (hM : CmShape)
    (hN : PokeDireJets Ar) : Assembly.PokeModel (liftPoke (enc flagsOf) (pokeS Ar)) :=
  pokeModel_of_fullOther hF (pokeOther13_of_fast hR.fastPoke hG hC hM hN)

end Glue
end SkaModel
end Formalization
