import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_0_2_0

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^0/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^0/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_blob1_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^0/$/^2/$».row.k

theorem trim_trace_hints_blob1_formula : store.env «s5/trim-trace-hints/$/^0/$/^2/$».row.f = formula6 := bell6_formula

theorem trim_trace_hints_blob1_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^2/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^2/$».nomm := trim_trace_hints_blob1_formula ▸ «s5/trim-trace-hints/$/^0/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `blob1` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`o b keep ends stk` any nouns that are their encodings, where the model `blobC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^0/$/^2».link (lib : Lib) {ctx swalk sgs : Noun} (o : Nat) (b : Blob) (keep : KSet) (ends : KEnds) (stk : KStk) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (x_o x_b x_keep x_ends x_stk : Noun),
      fits store trim_trace_hints_blob1_context ctx →
      x_o = (A o) → x_b = b.toNoun → x_keep = (ksetN keep) → x_ends = (kendsN ends) → x_stk = (HoonMap.toNoun (listNoun siteN) stk) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C (C x_o x_b) (C formula7 (C swalk (C (C x_keep x_ends) (C x_stk (C formula8 (C sgs ctx)))))))) formula6
        = some (Tone.zero (blobC stk keep ends o b).toNoun) := by
  link_no_info (
  intro x_o x_b x_keep x_ends x_stk hctx hx_o hx_b hx_keep hx_ends hx_stk gul tr; subst hx_o hx_b hx_keep hx_ends hx_stk; unfold blobC
  all_goals (
    obtain ⟨par, body, fin⟩ := b)
  all_goals (try rw [trim_trace_hints_blob1_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^0/$/^2/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, blob_open, blobC, flag, formula17, hasBy_link, hasByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^0/$/^2/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, blob_open, blobC, flag, formula17, hasBy_link, hasByT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/trim-trace-hints/$/^0/$/^2/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw («s5/trim-trace-hints/$/^0/$/^2/$/^0».link lib) (first | assumption | rfl | prove_fits! | prove_fits_door! | prove_fits | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [blob_open, blobC, flag, formula17, hasBy_link, hasByT_link, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^0/$/^2/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, blob_open, blobC, flag, formula17, hasBy_link, hasByT_link, slotLit]) | link_context | link_split_if | (link_stuck [blob_open, blobC, flag, formula17, hasBy_link, hasByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [blob_open, blobC, flag, formula17, hasBy_link, hasByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
