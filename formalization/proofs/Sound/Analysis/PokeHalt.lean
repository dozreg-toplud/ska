import proofs.Sound.Analysis.PokeAna
import proofs.Sound.Analysis.BakeFinal

/-!
# When `+poke` answers `%full`: the loops that must end

`FullAnswers` (`Contract.lean`, `Premises.halting` of `proofs/Top/Assembly.lean`)
asks that `+poke` answer every `%full` poke from a state that satisfies its
invariant.  Two statements on the loops of the baking:

* `BakeEnds`: the worklist of `+bake-graph` ends within its fuel;
* `FinalEnds`: the final pass of `+bake-graph` (`+know` under every bake,
  `+pick` and `+huge:so` for every site) does not crash.  It always holds
  (`finalEnds_always`, from `finalPass_some` of `BakeFinal.lean`).

What is proved of the loops here: the worklist does not depend on extra
fuel (`bakeLoop_mono`), so `BakeEnds` holds of any fuel function at least
as large as one that works; and a bake only loses knowledge (`rebakeG_grows`:
every noun of the old bake fits the new one).
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace Bake

variable {M : Type → Type → Type} [Treap M]

/-- **More fuel does not change what the worklist gives.** -/
theorem bakeLoop_mono (E : BEnv M) : ∀ (n k : Nat) (q : List Bell) (qs : M Bell Unit) (st st' : BSt M),
    bakeLoop E n q qs st = some st' → bakeLoop E (n + k) q qs st = some st'
  | 0, _, _, _, _, _, h => by simp [bakeLoop] at h
  | n + 1, k, [], qs, st, st', h => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simpa [bakeLoop] using h
  | n + 1, k, cur :: rest, qs, st, st', h => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [bakeLoop, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p, h1, h2⟩ := h
    exact ⟨p, h1, bakeLoop_mono E n k _ _ _ _ h2⟩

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

/-- **The final pass never crashes** once the worklist ends. -/
theorem finalEnds_always (lib : Lib) (env : Env R) (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (fuel : Noun → Noun → LongB M → J → Nat) (regOf : J → R) :
    FinalEnds lib env jet fold frozen fuel regOf :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => finalPass_some h

end PokeM

end SkaModel
end Formalization
