import proofs.generated.Link.TrimTraceHints.SecondFact.Common

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^0/$/^1/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^0/$/^1/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_diff_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row.k

theorem trim_trace_hints_diff_formula : store.env «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row.f = formula3 := bell3_formula

theorem trim_trace_hints_diff_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm := trim_trace_hints_diff_formula ▸ «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `diff` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`a c keep` any nouns that are their encodings, where the model `diffC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^0/$/^1/$/^0».link (lib : Lib) {ctx shad sjumps sg send sb stop swalk sends sstk sgs : Noun} (a c : List (Nat × Nat)) (keep : KSet) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : KSet) (x_a x_c x_keep : Noun),
      fits store trim_trace_hints_diff_context ctx → diffC a c keep = some rs →
      x_a = (listNoun siteN a) → x_c = (listNoun siteN c) → x_keep = (ksetN keep) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C x_a x_c) (C shad (C formula4 (C sjumps (C sg (C send (C sb (C stop (C formula7 (C swalk (C (C x_keep sends) (C sstk (C formula8 (C sgs ctx))))))))))))))) formula3
        = some (Tone.zero (ksetN rs)) := by
  link_no_info (
  fun_induction diffC a c keep <;> intro rs x_a x_c x_keep hctx he hx_a hx_c hx_keep gul tr <;> subst hx_a hx_c hx_keep
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [trim_trace_hints_diff_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, listNoun, siteN_mk, kGas2_link, siteN_inj, flag, formula13, gasInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, listNoun, siteN_mk, kGas2_link, siteN_inj, flag, formula13, gasInT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, siteN_mk, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNoun, siteN_mk, kGas2_link, siteN_inj, flag, formula13, gasInT_link, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, listNoun, siteN_mk, kGas2_link, siteN_inj, flag, formula13, gasInT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, siteN_mk, kGas2_link, siteN_inj, flag, formula13, gasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, siteN_mk, kGas2_link, siteN_inj, flag, formula13, gasInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
