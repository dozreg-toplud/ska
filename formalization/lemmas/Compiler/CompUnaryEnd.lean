import lemmas.Compiler.CompKerfLink
import lemmas.Compiler.CompUnary
import lemmas.Compiler.RoadPure

/-!
# The end of `+compile-unary`: `+run`, then `+kerf`

`cu_run_kerf`: from the entry state of `+compile-unary` (`cu_entry_run`),
the pill's `+run` on a pure nomm with no `%6` and `tenOk`, then the pill's
`+kerf` on the `next` it returns, with the state it returns put into the
door, is the model's `runL` then `kerf` (the first two steps of
`finishLU`).  The `next` is fork-free and its looks are not at `0`
(`cra_run_lok`), and `soft` stays the empty map of the entry, so
`comp_kerf` applies.

`road-pure` of `+compile-unary` is the noun of `+ska-poke`'s (`cu_rp_at`:
axis `254` of `compTypes`, which is axis `62` of `ana`), so the link of
`RoadPure.lean` applies to its trap as it is: the gate returns `y` exactly
when the trap does (`cu_rp_iff`, for every trap).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- **`road-pure` returns `y` exactly when its trap does**, for every trap
`T` (the proof of `ska_poke_iff`, for any trap). -/
theorem cu_rp_iff (T y : Noun) : nock (C rpBat (C T rpCtx)) rpBat = some y ↔ nock T rpK = some y := by
  rw [rp_run_iff T rpCtx rpL5 y rp_l4 rp_l5 rp_mean_at]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨n, hn⟩ := mink_of_evalH rpLib (A 0) (SkaModel.Eval.toEvalH (eval_of_nock h))
    exact ⟨⟨y, n, hn []⟩, h⟩

end Compiler
end Formalization
