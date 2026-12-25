import proofs.Sound.Analysis.PokeBake
import proofs.Sound.Interpreter.Statements

/-!
# The model of `+poke` of the compiler

A model of `+poke` (`nock-compilation.hoon`) on a state `CSt`: the parts of `long-ska` that the code table depends on
(`LongB`, `PokeBake.lean`), the rest of `long-ska` (`jets`, abstract), `jets-hot` (abstract) and the cache, whose
`mono`, `nary` and `sccs` maps are modelled and whose `inl` and `sure` maps are abstract.  `+compiled-mono`
(`compiledMono`), `+compiled-nary` (`compiledNary`) and the `%full` and `%dire` branches (`pokeS`) are modelled arm by
arm; `+scc-of`, `+compile-unary`, `+compile-scc`, `+optimize`, the analysis with its baking (`+ska-poke`, modelled as
`skaPokeB` in `PokeBake.lean`), the jetted-root test of `%full` and the `%jets` and `%fast` branches are the parameters
`Arms`.  `straight` and `straight-out` are one type here.
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace PokeM

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR : Type}

/-! ## The model -/

/-- The cache: `mono`, `nary`, `sccs`, and the rest (`inl`, `sure`). -/
structure Cache (M : Type → Type → Type) (Map : Type → Type) (CR : Type) where
  mono : M Bell (Straight Map)
  nary : M Bell (Straight Map)
  sccs : M Bell (M Bell Unit)
  rest : CR

/-- The compiler's state. -/
structure CSt (M : Type → Type → Type) (Map : Type → Type) (J H CR : Type) where
  long : LongB M
  jets : J
  hot : H
  cache : Cache M Map CR

/-- The arms `+poke` calls that the model takes as parameters. -/
structure Arms (M : Type → Type → Type) (Map : Type → Type) (J H CR : Type) where
  /-- `+ska-poke` on `[&+sub fol]`: the root bell, the new code state, the
  new jets state, and `new` (the registrations, as their noun). -/
  skaPoke : Noun → Noun → LongB M → J → H → Option (Bell × LongB M × J × Noun)
  /-- The `%full` branch for a root that is a jetted arm with a hot driver:
  the straight with one `%jsf`. -/
  jetRoot : J → H → Bell → Option (Straight Map)
  /-- `+scc-of`. -/
  sccOf : Bell → LongB M → M Bell (M Bell Unit) → Option (M Bell Unit × M Bell (M Bell Unit))
  /-- `+compile-unary`. -/
  compileUnary : Bell → M Bell Unit → LongB M → J → H → Cache M Map CR →
    Option ((Straight Map × M Bell (Straight Map)) × Cache M Map CR)
  /-- `+compile-scc`. -/
  compileScc : M Bell Unit → LongB M → J → H → Cache M Map CR → Option (M Bell (Straight Map) × Cache M Map CR)
  /-- `+optimize`. -/
  optimize : Straight Map → Straight Map
  /-- The `%jets` branch: the stale bells, the jets state, `jets-hot`, the
  cache. -/
  jetsPoke : CSt M Map J H CR → Noun → Option (List Bell × J × H × Cache M Map CR)
  /-- The `%fast` branch: the jets state and the cache. -/
  fastPoke : CSt M Map J H CR → Bool → Noun → Option (J × Cache M Map CR)

variable (A : Arms M Map J H CR)

/-- `+compiled-mono`: the cached form, or `+compile-unary`'s, cached. -/
def compiledMono (st : CSt M Map J H CR) (b : Bell) (scc : M Bell Unit) : Option (Straight Map × Cache M Map CR) :=
  match Treap.get st.cache.mono b with
  | some s => some (s, st.cache)
  | none => (A.compileUnary b scc st.long st.jets st.hot st.cache).map fun r =>
      (r.1.1, { r.2 with mono := Treap.put r.2.mono b r.1.1 })

/-- `+compiled-nary`: the cached form, or `+compile-scc`'s. -/
def compiledNary (st : CSt M Map J H CR) (b : Bell) (scc : M Bell Unit) : Option (Straight Map × Cache M Map CR) :=
  match Treap.get st.cache.nary b with
  | some s => some (s, st.cache)
  | none => (A.compileScc scc st.long st.jets st.hot st.cache).bind fun r =>
      (Treap.get r.1 b).map fun s => (s, r.2)

/-- `+scc-of`, then `+compiled-mono` or `+compiled-nary`, then `+optimize`,
as the `%full` and `%dire` branches do. -/
def compileStep (st : CSt M Map J H CR) (b : Bell) (mono : Bool) : Option (Straight Map × CSt M Map J H CR) :=
  (A.sccOf b st.long st.cache.sccs).bind fun r =>
  let st1 : CSt M Map J H CR := { st with cache := { st.cache with sccs := r.2 } }
  ((if mono then compiledMono A st1 b r.1 else compiledNary A st1 b r.1)).map fun p =>
    (A.optimize p.1, { st1 with cache := p.2 })

/-- `+poke`, on a valid ovum. -/
def pokeS (st : CSt M Map J H CR) : Ovum → Option (Prod Map × CSt M Map J H CR)
  | Ovum.full s f => (A.skaPoke s f st.long st.jets st.hot).bind fun r =>
      let st1 : CSt M Map J H CR := { st with long := r.2.1, jets := r.2.2.1 }
      match A.jetRoot r.2.2.1 st.hot r.1 with
      | some out => some (Prod.ir r.1 out r.2.2.2, st1)
      | none => (compileStep A st1 r.1 true).map fun p => (Prod.ir r.1 p.1 r.2.2.2, p.2)
  | Ovum.dire b m => (compileStep A st b m).map fun p => (Prod.ir b p.1 (Noun.atom 0), p.2)
  | Ovum.jets p => (A.jetsPoke st p).map fun r =>
      (Prod.drop r.1, { st with jets := r.2.1, hot := r.2.2.1, cache := r.2.2.2 })
  | Ovum.fast r p => (A.fastPoke st r p).map fun q => (Prod.nil, { st with jets := q.1, cache := q.2 })

/-! ## On nouns

The final theorem takes the compiler's state as a noun.  `proofs/Link/Interpreter/PokeFrame.lean` and the bridge
(`proofs/Link/State/Bridge.lean`) carry the model of this file there. -/

section Lift

variable {σ τ : Type} {Map' : Type → Type}

variable {enc : σ → τ} {poke : σ → Ovum → Option (Prod Map' × σ)}

variable [HoonMap Map']

end Lift

end PokeM

end SkaModel
end Formalization
