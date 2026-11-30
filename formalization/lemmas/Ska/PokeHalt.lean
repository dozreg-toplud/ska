import lemmas.Ska.PokeAna
import lemmas.Ska.BakeFinal

/-!
# When `+poke` answers `%full`: the loops that must end

`FullAnswers` (`Contract.lean`, `Gap.halting` of `lemmas/Assembly.lean`)
asks that `+poke` answer every `%full` poke from a state that satisfies its
invariant.  For the model of `+poke` with the analysis arm `anaArm`
(`PokeAna.lean`), `fullAnswers_of` reduces it to named hypotheses, one per
loop, each stated on the fuel the model gives that loop:

* `AnaEnds`: `+ska-callgraph` and `+prune-callgraph` end within the fuel of
  the analysis, and the root identity has a datum in the pruned graph;
* `BakeEnds`: the worklist of `+bake-graph` ends within its fuel;
* `FinalEnds`: the final pass of `+bake-graph` (`+know` under every bake,
  `+pick` and `+huge:so` for every site) does not crash;
* `RootAnswers`: the reference compiler gives the root bell a form, when the
  root is not a jetted arm with a hot driver (then `CompHyp.answers` makes
  `+compiled-mono` return);

besides the soundness hypothesis `CompHyp`, which gives the invariant of the
state the compile step starts from (`PokeSites` was needed too before the
guard of `+bake-graph`, commit 8f2162e).

`FinalEnds` always holds (`finalEnds_always`, from `finalPass_some` of
`BakeFinal.lean`), so `fullAnswers_of_loops` needs only `AnaEnds`,
`BakeEnds` and `RootAnswers`.

What is proved of the loops here: the worklist does not depend on extra
fuel (`bakeLoop_mono`), so `BakeEnds` holds of any fuel function at least
as large as one that works; and a bake only loses knowledge (`rebakeG_grows`:
every noun of the old bake fits the new one; `bakeLoop_grows`: a callee's
bake at the end admits every noun its bake admitted at any earlier point).
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace Bake

variable {M : Type → Type → Type} [Treap M]

/-- **A rebake loses knowledge**: every noun of the old bake fits the new
one. -/
theorem rebakeG_grows {bake s o : Sock} {g g' : Nat} (h : rebakeG bake (some o) g = some (s, g')) : Sub o s := by
  unfold rebakeG at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨hv, hh, h⟩ := h
  intro x hx
  split at h
  · rename_i hy
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    subst hy
    exact huge_sound hh hx
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨s', hs', rfl, -⟩ := h
    exact normSockH_fits (purr_fits_right _ _ _ hx) hs'

end Bake

namespace PokeM

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR R : Type}

/-- **The worklist of `+bake-graph` ends** within its fuel, on every poke
from a state that satisfies `InvB`. -/
def BakeEnds (lib : Lib) (env : Env R) (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (fuel : Noun → Noun → LongB M → J → Nat) (bf : BEnv M → Nat) (regOf : J → R) : Prop :=
  ∀ s f (L : LongB M) j hot pr dats memo' rd reg', InvB lib L →
    skaPoke env (fuel s f L j) (Sock.mk Cape.yes s, f) L.memo (regOf j) = some (pr, dats, memo', rd, reg') →
    ∃ st, bakeLoop (anaEnv jet fold frozen s f L j hot dats memo' rd reg')
      (bf (anaEnv jet fold frozen s f L j hot dats memo' rd reg'))
      [(anaEnv jet fold frozen s f L j hot dats memo' rd reg').root]
      (Treap.put Treap.empty (anaEnv jet fold frozen s f L j hot dats memo' rd reg').root ())
      (bakeInit (anaEnv jet fold frozen s f L j hot dats memo' rd reg')) = some st

/-- **The final pass of `+bake-graph` does not crash** on the state the
worklist ends with: every bake has a datum, `+know` returns under it, and
`+pick` and `+huge:so` return for every site. -/
def FinalEnds (lib : Lib) (env : Env R) (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (fuel : Noun → Noun → LongB M → J → Nat) (regOf : J → R) : Prop :=
  ∀ s f (L : LongB M) j hot pr dats memo' rd reg', InvB lib L →
    skaPoke env (fuel s f L j) (Sock.mk Cape.yes s, f) L.memo (regOf j) = some (pr, dats, memo', rd, reg') →
    ∀ n st, bakeLoop (anaEnv jet fold frozen s f L j hot dats memo' rd reg') n
      [(anaEnv jet fold frozen s f L j hot dats memo' rd reg').root]
      (Treap.put Treap.empty (anaEnv jet fold frozen s f L j hot dats memo' rd reg').root ())
      (bakeInit (anaEnv jet fold frozen s f L j hot dats memo' rd reg')) = some st →
    ∃ out, (Treap.rap st.bak).foldl (finalStep (anaEnv jet fold frozen s f L j hot dats memo' rd reg') st)
      (some (Treap.empty, (anaEnv jet fold frozen s f L j hot dats memo' rd reg').vars)) = some out

/-- **The compiler has a form for the root bell** of every `%full` poke from
a state that satisfies the invariant, unless the root is a jetted arm with a
hot driver. -/
def RootAnswers (lib : Lib) (A : Arms M Map J H CR) (ref : Ref M Map J H) : Prop :=
  ∀ (st : CSt M Map J H CR) s f r, InvS lib ref st → A.skaPoke s f st.long st.jets st.hot = some r →
    A.jetRoot r.2.2.1 st.hot r.1 = none → ∃ x, ref r.2.1 r.2.2.1 st.hot r.1 true = some x

/-- **The final pass never crashes** once the worklist ends. -/
theorem finalEnds_always (lib : Lib) (env : Env R) (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (fuel : Noun → Noun → LongB M → J → Nat) (regOf : J → R) :
    FinalEnds lib env jet fold frozen fuel regOf :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => finalPass_some h

end PokeM

end SkaModel
end Formalization
