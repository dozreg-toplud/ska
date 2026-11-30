import lemmas.Compiler.CompRunAll
import lemmas.Compiler.CompCtx

/-!
# `+compile-unary`: the entry state of its run

`+compile-unary` (line 3390 of `nock-compilation.hoon`) is arm `2810` of
`K` (`compK`, axis `63` of `cor`), found by the cord `%compile-unary` of its
`%fast` hint inside the arm (`cu_fast_at`).  Its gate runs the trap `|.`
under `road-pure` (`+mule` of `vi`), and the trap, after `+compile-scc-in`
and the call of `+comp`, runs

    =|  gen=line-short
    =.  cache.gen  cache

as `[8 [1 cuBunt] [7 [10 [766 [0 4079]] [0 1]] REST]]`: the bunt of
`line-short` is a constant of the formula (`cu_bunt_at`, at axis
`6035972415486` of `compK`), and the edit writes the sample's `cache`
(axis `4079` of the subject after the push) at axis `766`, which is
`cache` (axis `510`) of the state at axis `2`.  The constant is

    [0 1 0 %run ~ ~ ~ [~ ~ ~ ~ ~] ~ ~]

(`re-gen` `0`, `bo-gen` `1`, `id-gen` `0`, `mode` `%run`, empty `blocks`,
`tags`, `cond`, the bunt of `comp-cache`, empty `soft` and `sofs`).  With
`cache` set it is `genNoun genEntry ⟨cache, ~, ~⟩` (`cu_entry_noun`), whose
`soft` is empty (`cu_entry_nosoft`), so `comp_run_entry` applies to the
run that follows (`cu_entry_run`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

/-- The bunt of `line-short` in the Nock of `+compile-unary`. -/
def cuBunt : Noun :=
  C (A 0) (C (A 1) (C (A 0) (C (A 0x6e7572) (C (A 0) (C (A 0) (C (A 0)
    (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))) (C (A 0) (A 0)))))))))

/-- The rest of the state of the entry: `cache` set, `soft` and `sofs`
empty. -/
def cuRest (cache : Noun) : GenRest := ⟨cache, A 0, A 0⟩

/-- `soft` is empty at the entry. -/
theorem cu_entry_nosoft (cache : Noun) : (cuRest cache).NoSoft := by
  intro o
  rfl

/-- The push and the edit: the trap's subject `S` with `cache` at axis
`2031` becomes `[genNoun genEntry (cuRest cache) S]`. -/
theorem cu_entry_step (S R cache : Noun) (hc : slot? 2031 S = some cache) :
    nock S (C (A 8) (C (C (A 1) cuBunt) (C (A 7) (C (C (A 10) (C (C (A 766) (C (A 0) (A 4079)))
      (C (A 0) (A 1)))) R))))
      = nock (C (genNoun (genEntry : Gen (TreapMap mugF)) (cuRest cache)) S) R := by
  simp only [nock_exec, hc, Option.bind_some]
  rfl

end Compiler
end Formalization
