import proofs.Sound.Analysis.PokeLeavesF
import proofs.Sound.Analysis.PokeHalt
import proofs.Sound.Analysis.KruskalBT
import proofs.Sound.Interpreter.Contract

/-!
# The glue of `FullAnswers`, on the poke model `pokeS`

`FullAnswers poke InvC` (`proofs/Sound/Interpreter/Contract.lean`) is the field `halting` of the top statement: every
`%full` poke returns.  The poke model is `pokeS A` of `proofs/Sound/Analysis/PokeModel.lean`: `+poke` over the arms `A
: Arms` (`skaPoke`, `jetRoot`, `sccOf`, `compileUnary`, `optimize`, ...).

`FullAnswers (pokeS A) InvC` comes down to two facts about the arms after the scan:

* `+scc-of` returns at the root bell;
* `+compile-unary` returns at the root bell when `mono.cache` has no entry for it.

`compileStep_mono_some` is that step: the compile by subject returns when the two return.

The scan itself is discharged by theorems of `proofs/Sound/Analysis` (put together in `ScanArmRet.lean`), at the fuels `anaFuel`, `bakeFuel`:

* `+ska-callgraph` and `+prune-callgraph` return: `cgHalts_of_rg` with `Ana.kruskalBT`, then `anaHalts_of_cgHalts`
  and `anaEndsN_of_halts`.  It takes `env.he = heSock`, `FastOK env RG` (the abstract `+register-fast` returns and
  keeps `RG`), and of the state `ScanInv`: `InvB`, a memo with no callees, registrations in `RG`;
* the worklist of `+bake-graph` ends: `bakeEnds_of_drops (bakeDrops_of_ok pokeBakeOK)`, no hypothesis;
* its final pass returns: `finalEnds_always`.

`+optimize` is a TOTAL function in the type of `Arms` (`optimize : Straight Map → Straight Map`): the model `pokeS`
ASSUMES that `+optimize` returns.

The jetted root (`A.jetRoot` gives a straight) needs no compile: that branch returns at once.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR R : Type}

/-- **What the scan takes of the state**: the invariant of the scan, a memo with no callees, registrations in
`RG`. -/
structure ScanInv (lib : Lib) (regOf : J → R) (RG : R → Prop) (st : CSt M Map J H CR) : Prop where
  invB : InvB lib st.long
  memo : MemoNoCallees st.long.memo
  rg : RG (regOf st.jets)

omit [HoonMap Map] in
/-- The compile step by subject returns when `+scc-of` returns and, on a miss of `mono.cache`, `+compile-unary`
returns (`+optimize` is total in the model). -/
theorem compileStep_mono_some (A : Arms M Map J H CR) (st : CSt M Map J H CR) (b : Bell)
    (q : M Bell Unit × M Bell (M Bell Unit)) (hq : A.sccOf b st.long st.cache.sccs = some q)
    (hu : Treap.get st.cache.mono b = none →
      ∃ u, A.compileUnary b q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some u) :
    ∃ p, compileStep A st b true = some p := by
  cases hm : Treap.get st.cache.mono b with
  | some s0 => simp [compileStep, compiledMono, hq, hm]
  | none =>
    obtain ⟨u, hu'⟩ := hu hm
    simp [compileStep, compiledMono, hq, hm, hu']

end Formalization.SkaModel.Total
