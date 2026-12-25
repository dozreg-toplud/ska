import proofs.Sound.Analysis.PokeModel

/-!
# `+ska-poke` as the analysis arm of `+poke`

* `skaPoke_root_fits`: the code requirement of the root datum of a poke holds of the subject `sub`: a run's code
  requirement is `+app:ca` of its want on its subject sock, and a memo hit's is one that the subject sock provides.
* `anaEnv`: the environment of the analysis read from the state of the pokes.
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace Bake

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The root datum's code requirement holds of every noun of the root's
sock.** -/
theorem skaPoke_root_fits {lib : Lib} (env : Env R) {n : Nat} {root : Ident} {memo memo' : Memo M}
    {reg reg' : R} {code : Bell → Option Nomm} {pruned : Callgraph M} {dats : M Bell (FDatum M)}
    {rd : FDatum M} (hinv : PokeInv lib memo code) (hw : WellFormed root.1) (hnr : NormSock root.1)
    (hnvr : root.1 ≠ Sock.void) (h : skaPoke env n root memo reg = some (pruned, dats, memo', rd, reg')) :
    ∀ x, Fits root.1 x → Fits rd.less x := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, regG⟩, hg, pr, hpr, rd', hrd, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -, rfl, -⟩ := he
  obtain ⟨G, hG, hcovP, -, -, -⟩ := skaCallgraph_prunedM (lib := lib) (code := code) env memo hinv.wf
    hinv.memoNorm hinv.keys hinv.ok hw hnr hnvr hg hpr
  have he := hcovP root rd' hrd
  intro x hx
  show Fits (entOf root rd').d.less x
  rcases hG _ he with ⟨_, _, _, _, gen', _, _, _, _, ⟨w, hle⟩, _⟩ | ⟨m, _, _, _, ht, _, hd⟩
  · rw [hle]
    exact app_fits _ _ _ hx
  · simp only [hitTest, Option.bind_eq_some_iff] at ht
    obtain ⟨h1, hh, ht⟩ := ht
    cases h1 with
    | false => simp at ht
    | true =>
      rw [hd]
      exact huge_sound hh hx

end Bake

namespace PokeM

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR R : Type}

/-- The `+bake-graph` environment of the poke `[&+sub fol]` from the state
`L`, once the analysis has given `dats`, `memo'`, `rd` and `reg'`. -/
def anaEnv (jet : H → J → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool) (s f : Noun)
    (L : LongB M) (j : J) (hot : H) (dats : M Bell (FDatum M)) (memo' : Memo M) (rd : FDatum M) (reg' : R) :
    BEnv M :=
  pokeEnv (jet hot j (pokeDat dats memo') reg') fold frozen L.vars (Sock.mk Cape.yes s, f) dats memo' rd

/-! ## With the guard of `+bake-graph`

The guard of `+bake-graph` makes every bake lie under its code bell's code requirement
(`bakesImply`), so nothing about the bakes is a hypothesis on the poke. -/

end PokeM

end SkaModel
end Formalization
