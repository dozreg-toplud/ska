import lemmas.Compiler.CompSccCall

/-!
# `+compile-scc-in` and `+compile-unary` on an SCC of one bell, with indirect calls

The theorems of `CompSccOne.lean` (`csi_gate_scc_one_f`, `cu_gate_scc_one_f`)
and the chain under them (`fin_gate_finishLF`, `mem_to_finish`, `mem_gate`,
`csi_gate_one`, `csi_gate_scc_one_m`, `mem_gate_none`), for a nomm of the
fragment with indirect calls (`indOk`), against the models with calls:
`finishLFC env` (the final pass with `runLC env ~`) and `finishLUC env`
(`+compile-unary`), for every `env`.  The proofs are those of the pure
fragment with the run link `comp_run_entry_c` and the facts of
`CompSccCall.lean` (`mem_cond_frag_c`, `args_frag_c`, `scc_sur_frag_c`,
`inl_gate_ind`, `cu_gate_c`) in place of their pure versions.

What survives unchanged of the hypotheses of `cu_gate_scc_one_f`: `hnary`,
`hnmap`, `hsmap` (statements on `nary.cache`, `sure.cache`), `NoSelfCall`
(on `calls.long-ska`: an indirect call has no callee there), `InlOK` (on
`inl.cache` and `code.long-ska`; `+inlined` is the identity on
`indPure` nomms, `inl_gate_ind`), `hgot`, `hv`.  What changes: the fragment
(`indOk nm`, `indOk n` instead of pure, `%6`-free, `tenOk`), and
`NoBakeOne` becomes `NoBakeOneC env` (the same statement on the run of
`runLC env ~`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- **`finishLFC` is the run with calls, the check of `args`,
`+need-ord-alloc-regs`, then `finTail`.** -/
theorem finishLFC_tail (env : CallEnv) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) :
    finishLFC (S := CSet) (Map := TreapMap mugF) env nm ord less bake
      = (runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF))).bind fun (nex, g1) =>
          if nex.th.args ≠ [] then Option.none else
          (needOrdAllocRegs ord g1).bind fun (nedF, g2) => finTail nedF less nex.th.there nex.laz bake g2 := rfl









end Compiler
end Formalization
