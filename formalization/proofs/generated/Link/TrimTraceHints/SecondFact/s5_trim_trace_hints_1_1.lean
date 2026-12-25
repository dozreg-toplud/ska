import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_1_1_0

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^1/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.TrimTraceHints
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/trim-trace-hints/$/^1/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_join_context : Knowledge := Knowledge.slotP store [true, true] «s5/trim-trace-hints/$/^1/$/^1/$».row.k

theorem trim_trace_hints_join_formula : store.env «s5/trim-trace-hints/$/^1/$/^1/$».row.f = formula12 := bell12_formula

theorem trim_trace_hints_join_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^1/$».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^1/$».nomm := trim_trace_hints_join_formula ▸ «s5/trim-trace-hints/$/^1/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `join` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`m acc` any nouns that are their encodings, where the model `joinT` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^1/$/^1».link (lib : Lib) {ctx : Noun} (m acc : KCnt) (hl2 : slot? 16777215 ctx = some Pill.layer2) (hl1 : slot? 33554431 ctx = some Pill.layer1) :
    ∀ (x_m x_acc : Noun),
      fits store trim_trace_hints_join_context ctx →
      x_m = (Ana.Treap.toNoun (M := FinMap) A m) → x_acc = (Ana.Treap.toNoun (M := FinMap) A acc) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C (C x_m x_acc) ctx)) formula12
        = some (Tone.zero (Ana.Treap.toNoun (M := FinMap) A (joinT m acc))) := by
  link_no_info (
  intro x_m x_acc hctx hx_m hx_acc gul tr; subst hx_m hx_acc; unfold joinT
  all_goals (try rw [trim_trace_hints_join_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^1/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^1/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (joinK_link lib m acc) (first | link_kernel_rfl | rfl | (intro kn va vb gul tr; exact «s5/trim-trace-hints/$/^1/$/^1/$/^0».link lib kn va vb (by simp [nock_exec, *]) _ _ _ (by prove_fits!) rfl rfl rfl gul tr))) | (link_peek <;> (try link_norm [slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^1/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, slotLit]) | link_context | link_split_if | (link_stuck [slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
