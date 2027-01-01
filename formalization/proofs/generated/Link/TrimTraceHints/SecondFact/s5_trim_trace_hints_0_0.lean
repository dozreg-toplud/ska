import proofs.generated.Link.TrimTraceHints.SecondFact.Common

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_body_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^0/$/^0/$».row.k

theorem trim_trace_hints_body_formula : store.env «s5/trim-trace-hints/$/^0/$/^0/$».row.f = formula2 := bell2_formula

theorem trim_trace_hints_body_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^0/$».nomm := trim_trace_hints_body_formula ▸ «s5/trim-trace-hints/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `body` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`i g body o keep ends` any nouns that are their encodings, where the model `bodyC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^0/$/^0».link (lib : Lib) {ctx sb stop swalk sstk sgs : Noun} (i : Nat) (g : List (Nat × Nat)) (body : List Pole) (o : Nat) (keep : KSet) (ends : KEnds) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (x_i x_g x_body x_o x_keep x_ends : Noun),
      fits store trim_trace_hints_body_context ctx →
      x_i = (A i) → x_g = (listNoun siteN g) → x_body = (listNoun Pole.toNoun body) → x_o = (A o) → x_keep = (ksetN keep) → x_ends = (kendsN ends) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C x_i (C x_g x_body)) (C sb (C stop (C formula7 (C (C x_o swalk) (C (C x_keep x_ends) (C sstk (C formula8 (C sgs ctx)))))))))) formula2
        = some (Tone.zero (unitNoun (fun x => (C (listNoun siteN x.1) (C (ksetN x.2.1) (kendsN x.2.2)))) (bodyC o i g body keep ends))) := by
  link_no_info (
  fun_induction bodyC o i g body keep ends <;> intro x_i x_g x_body x_o x_keep x_ends hctx hx_i hx_g hx_body hx_o hx_keep hx_ends gul tr <;> subst hx_i hx_g hx_body hx_o hx_keep hx_ends
  all_goals (try rw [trim_trace_hints_body_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, siteN_mk, unitNoun_link_none, unitNoun_link_some, ↓pushB_fold, pushB_val, ↓stayB_fold, stayB_val, ↓popB_fold, popB_val, ↓quietB_fold, quietB_val, kPut_link, kGas_link, ePut_link, flag, formula10, putIn_link, putInT_link, formula11, putBy_link, putByT_link, formula12, gasInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, siteN_mk, unitNoun_link_none, unitNoun_link_some, ↓pushB_fold, pushB_val, ↓stayB_fold, stayB_val, ↓popB_fold, popB_val, ↓quietB_fold, quietB_val, kPut_link, kGas_link, ePut_link, flag, formula10, putIn_link, putInT_link, formula11, putBy_link, putByT_link, formula12, gasInT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, siteN_mk, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNoun, siteN_mk, unitNoun_link_none, unitNoun_link_some, ↓pushB_fold, pushB_val, ↓stayB_fold, stayB_val, ↓popB_fold, popB_val, ↓quietB_fold, quietB_val, kPut_link, kGas_link, ePut_link, flag, formula10, putIn_link, putInT_link, formula11, putBy_link, putByT_link, formula12, gasInT_link, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, siteN_mk, unitNoun_link_none, unitNoun_link_some, ↓pushB_fold, pushB_val, ↓stayB_fold, stayB_val, ↓popB_fold, popB_val, ↓quietB_fold, quietB_val, kPut_link, kGas_link, ePut_link, flag, formula10, putIn_link, putInT_link, formula11, putBy_link, putByT_link, formula12, gasInT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, siteN_mk, unitNoun_link_none, unitNoun_link_some, ↓pushB_fold, pushB_val, ↓stayB_fold, stayB_val, ↓popB_fold, popB_val, ↓quietB_fold, quietB_val, kPut_link, kGas_link, ePut_link, flag, formula10, putIn_link, putInT_link, formula11, putBy_link, putByT_link, formula12, gasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, siteN_mk, unitNoun_link_none, unitNoun_link_some, ↓pushB_fold, pushB_val, ↓stayB_fold, stayB_val, ↓popB_fold, popB_val, ↓quietB_fold, quietB_val, kPut_link, kGas_link, ePut_link, flag, formula10, putIn_link, putInT_link, formula11, putBy_link, putByT_link, formula12, gasInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
