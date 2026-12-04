import lemmas.Glue.Assemble15
import lemmas.Compiler.PokeLinkDifJu
import lemmas.Compiler.CompUnaryMiss

/-!
# `PokeOther13` with its `%fast` case proved (track P, README Gaps 23)

`pokeOther13_of_fast`: `PokeOther13` (P) from its `%dire` case alone
(`PokeDire`, derived in `Glue/PokeDireReach.lean`), for every `Ar` whose `fastPoke` is the model `fastPokeP` (the route's
`Route14.fastPoke`), at the reached states of P's `PGood9` (whose regs have `RegCore`: the
field `regsOK` of `PGood7`; the `+cole-match` shape is `cmShape`): the `%fast` case is
`pokeOther_fast` (`PokeLinkDifJu.lean`), the pill's branch linked by Hoon path.

`pokeModel_of_fast`: the poke leaf `PokeLeaves17.model` (`Assembly.PokeModel` of the pill's
poke) from its `%full` part (K), the route, `PGood9` at the reached cores and
`PokeDire`, through `pokeOther13_of_fast` and `pokeModel_of_fullOther`.

`direGood6_of`: the leaf `DireGood6` (P) from the route's `+scc-of` and `DireKey` (`%dire`
compiles keys only; checked: `tools/hoon/direkey.hoon`): `q.1` is the bell's SCC by
`sccOfP_is`, and the state with the new `sccs` is `PGood6` (`+scc-of` keeps `SccsGoodM` and the
old entries, `cacheGood_sccs`; the rest reads `long`, `jets` and the other caches).

`direKey_of`: `DireKey` is a theorem on the route's `+compile-unary` (`compileUnaryP_key`,
`Compiler/CompUnaryMiss.lean`: the sample of `+run` reads `+got:by` of `code` at the bell, which
crashes at a miss whatever `+compile-scc-in` did).  So `direGood6_route` gives `DireGood6` from
the route alone, and the leaf `CompLeaves16.direGood` is gone.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.PokeM FinMap

/-- **The `%dire` case of `PokeOther13`**: the interpreter's `%dire` is the model's on every
`CorIn` core.  Derived: `pokeDire_of` (`Glue/PokeDireReach.lean`).  (Until `PokeReach` was narrowed
to the issued pokes this was the leaf `PokeDireJets`, with the `%jets` pokes; no `%jets` poke is
a step now.) -/
def PokeDire (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)) : Prop :=
  ∀ cr, CorIn cr → ∀ (b : Bell) (m : Bool), pokeN cr (Ovum.dire b m).toNoun =
    (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.dire b m)).map fun r => C r.1.toNoun r.2

/-- **`PokeOther13` from its `%dire` case** and the `%fast` case proved. -/
theorem pokeOther13_of_fast {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    {Cls : Straight (TreapMap mugF) → Prop} (hF : Ar.fastPoke = fastPokeP)
    (hG : ∀ cr, PokeReach cr → ∃ st, PGood9 Cls st ∧ enc flagsOf st = cr)
    (hN : PokeDire Ar) : PokeOther13 Ar := by
  intro cr hc ov hh hf
  rcases iss_cases hh with ⟨s, f, rfl⟩ | ⟨rs, p, rfl⟩ | ⟨b, m, rfl⟩
  · exact absurd rfl (hf s f)
  · exact pokeOther_fast hF hG cr hc rs p
  · exact hN cr hc b m

end Compiler

namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The poke leaf `PokeLeaves17.model` with `%fast` proved**: from its `%full` part (K), the
route (its `fastPoke`), `PGood9` at the reached cores and `PokeDire` (P: `pokeDire_of`). -/
theorem pokeModel_of_fast {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hF : ∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2)
    (hG : ∀ cr, PokeReach cr → ∃ st, PGood9 OptTotal st ∧ enc flagsOf st = cr)
    (hN : PokeDire Ar) : Assembly.PokeModel (liftPoke (enc flagsOf) (pokeS Ar)) :=
  pokeModel_of_fullOther hF (pokeOther13_of_fast hR.fastPoke hG hN)

/-- **`%dire` compiles keys only** (proved: `direKey_of`): where `+scc-of` returns `q` and
`+compile-unary` returns on it at a `PGood6` state, the bell is a key of the code table.  Checked
on the real compiler: `tools/hoon/direkey.hoon` (a fresh state, `%dire` on a bell not in `code`:
`+scc-of` returns its singleton, then the poke crashes on `need`). -/
def DireKey (Ar : ArmsP) : Prop :=
  ∀ (st : PSt) b q r, PGood6 OptTotal st → InvK libP st.long → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileUnary b q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some r →
    ∃ e, FinMap.get st.long.code b = some e

/-- **`DireKey` from the route's `+compile-unary`**: the pill's gate crashes at a bell that is
not a key of `code` (`compileUnaryP_key`). -/
theorem direKey_of {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf) : DireKey Ar := by
  intro st b q r _ _ _ hu
  rw [hUA] at hu
  exact compileUnaryP_key flagsOf b q.1 st.long st.jets st.hot _ r hu

/-- **The state `+scc-of` returns at a key** (the `%dire` analogue of `mid_key` and `good6_mid`):
`q.1` is the key's SCC (`sccOfP_is`), and the state with the new `sccs` is `PGood6` (`+scc-of`
keeps `SccsGoodM` and the old entries, `cacheGood_sccs`; the rest reads `long`, `jets` and the
other caches). -/
theorem dire_mid {Ar : ArmsP} {Cls : Straight (TreapMap mugF) → Prop} (hSA : Ar.sccOf = sccOfP) {st : PSt}
    {b : Bell} {e : VarEntry FinMap} {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hg : PGood6 Cls st)
    (hb : FinMap.get st.long.code b = some e) (hq : Ar.sccOf b st.long st.cache.sccs = some q) :
    q.1 = sccSet st.long.code b ∧ PGood6 Cls { st with cache := { st.cache with sccs := q.2 } } := by
  have g3 := hg.good5.good4.good3
  obtain ⟨hsg, hx, hcl⟩ := sccOfKeeps_of hSA b st.long st.cache.sccs q g3.good2.cache.sccs hq
  rw [hSA] at hq
  obtain ⟨hsi, hq1⟩ := sccOfP_is g3.good2.closed hg.good5.sccsIs g3.good2.cache.sccs ⟨e, hb⟩ hq
  have h3 : PGood3 Cls { st with cache := { st.cache with sccs := q.2 } } :=
    ⟨⟨⟨g3.good2.good.maps, g3.good2.good.jets, g3.good2.good.inCls⟩, g3.good2.closed,
      cacheGood_sccs g3.good2.cache hsg hx⟩, g3.vars⟩
  exact ⟨hq1, ⟨good4_long hg.good5.good4 h3 rfl, hg.good5.invB, hsi, hcl hg.good5.sccsClosed, hg.good5.cole⟩,
    hg.coleDom⟩

/-- **`DireGood6` from `DireKey`** and the route's `+scc-of` (`dire_mid`). -/
theorem direGood6_of {Ar : ArmsP} (hSA : Ar.sccOf = sccOfP) (hK : DireKey Ar) : DireGood6 Ar := by
  intro st b q r hg hk hq hu
  obtain ⟨e, hb⟩ := hK st b q r hg hk hq hu
  exact ⟨⟨e, hb⟩, dire_mid hSA hg hb hq⟩

/-- **`DireGood6` from the route alone** (`+scc-of` is `sccOfP`, `+compile-unary` is
`compileUnaryP flagsOf`). -/
theorem direGood6_route {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf) : DireGood6 Ar :=
  direGood6_of hR.sccOf (direKey_of hR.compileUnary)

end Glue
end SkaModel
end Formalization
