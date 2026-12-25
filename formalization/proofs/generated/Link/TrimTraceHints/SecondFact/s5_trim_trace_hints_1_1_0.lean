import proofs.generated.Link.TrimTraceHints.SecondFact.Common

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^1/$/^1/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^1/$/^1/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_maxg_context : Knowledge := Knowledge.slotP store [true, true] «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row.k

theorem trim_trace_hints_maxg_formula : store.env «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row.f = formula10 := bell10_formula

theorem trim_trace_hints_maxg_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm := trim_trace_hints_maxg_formula ▸ «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `maxg` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`k v w` any nouns that are their encodings, where the model `max` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^1/$/^1/$/^0».link (lib : Lib) {ctx : Noun} (k : Noun) (v w : Nat) (hl1 : slot? 134217727 ctx = some Pill.layer1) :
    ∀ (x_k x_v x_w : Noun),
      fits store trim_trace_hints_maxg_context ctx →
      x_k = k → x_v = (A v) → x_w = (A w) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C (C x_k (C x_v x_w)) ctx)) formula10
        = some (Tone.zero (A (max v w))) := by
  link_no_info (
  intro x_k x_v x_w hctx hx_k hx_v hx_w gul tr; subst hx_k hx_v hx_w; unfold max
  all_goals (try rw [trim_trace_hints_maxg_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula25, max_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula25, max_link, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [formula25, max_link, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula25, max_link, slotLit]) | link_context | link_split_if | (link_stuck [formula25, max_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [formula25, max_link, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
