import proofs.generated.Link.TrimTraceHints.SecondFact.Common

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^1/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^1/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_pre1_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s5/trim-trace-hints/$/^1/$/^0/$».row.k

theorem trim_trace_hints_pre1_formula : store.env «s5/trim-trace-hints/$/^1/$/^0/$».row.f = formula11 := bell11_formula

theorem trim_trace_hints_pre1_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^0/$».nomm := trim_trace_hints_pre1_formula ▸ «s5/trim-trace-hints/$/^1/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `pre1` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`p out` any nouns that are their encodings, where the model `preOneT` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^1/$/^0».link (lib : Lib) {ctx sb suns : Noun} (p : Nat) (out : KOut) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ (x_p x_out : Noun),
      fits store trim_trace_hints_pre1_context ctx →
      x_p = (A p) → x_out = (HoonMap.toNoun (Ana.Treap.toNoun (M := FinMap) A) out) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula11 (C x_p (C sb (C formula15 (C (C suns x_out) ctx))))) formula11
        = some (Tone.zero (Ana.Treap.toNoun (M := FinMap) A (preOneT out p))) := by
  link_no_info (
  intro x_p x_out hctx hx_p hx_out gul tr; subst hx_p hx_out; unfold preOneT
  all_goals (try rw [trim_trace_hints_pre1_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^1/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, preOne_fold, formula26, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^1/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, preOne_fold, formula26, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [preOne_fold, formula26, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^1/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, preOne_fold, formula26, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) | link_context | link_split_if | (link_stuck [preOne_fold, formula26, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [preOne_fold, formula26, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
