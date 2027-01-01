import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_0_0
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_0_1
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_0_2

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_walk_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s5/trim-trace-hints/$/^0/$».row.k

theorem trim_trace_hints_walk_formula : store.env «s5/trim-trace-hints/$/^0/$».row.f = formula7 := bell7_formula

theorem trim_trace_hints_walk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s5/trim-trace-hints/$/^0/$».nomm := trim_trace_hints_walk_formula ▸ «s5/trim-trace-hints/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `walk` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`walk keep ends stk blocks` any nouns that are their encodings, where the model `walkC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^0».link (lib : Lib) {ctx stopo : Noun} (walk : List Nat) (keep : KSet) (ends : KEnds) (stk : KStk) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : TreapMap Hoon.mugF Blob) (x_walk x_keep x_ends x_stk x_blocks : Noun),
      fits store trim_trace_hints_walk_context ctx → walkC blocks walk stk keep ends = some rs →
      x_walk = (listNoun A walk) → x_keep = (ksetN keep) → x_ends = (kendsN ends) → x_stk = (HoonMap.toNoun (listNoun siteN) stk) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C x_walk (C (C x_keep x_ends) (C x_stk (C formula8 (C (C x_blocks stopo) ctx)))))) formula7
        = some (Tone.zero (HoonMap.toNoun Blob.toNoun rs)) := by
  link_no_info (
  fun_induction walkC blocks walk stk keep ends <;> intro rs x_walk x_keep x_ends x_stk x_blocks hctx he hx_walk hx_keep hx_ends hx_stk hx_blocks gul tr <;> subst hx_walk hx_keep hx_ends hx_stk hx_blocks
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [trim_trace_hints_walk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, Blob.toNoun, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, unitNoun_link_some, ↓finQuietW_fold, finQuietW_val, kGas_link, flag, finQuiet_clq, finQuiet_eqq, finQuiet_brn, finQuiet_brz, finQuiet_hop, finQuiet_jmp, finQuiet_jmf, finQuiet_jsp, finQuiet_jsf, finQuiet_don, finQuiet_dox, finQuiet_bom, finQuiet_lti, formula12, gasInT_link, formula13, getBy_link, getByT_link, formula18, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, Blob.toNoun, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, unitNoun_link_some, ↓finQuietW_fold, finQuietW_val, kGas_link, flag, finQuiet_clq, finQuiet_eqq, finQuiet_brn, finQuiet_brz, finQuiet_hop, finQuiet_jmp, finQuiet_jmf, finQuiet_jsp, finQuiet_jsf, finQuiet_don, finQuiet_dox, finQuiet_bom, finQuiet_lti, formula12, gasInT_link, formula13, getBy_link, getByT_link, formula18, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^0/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, siteN_mk, nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^0/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, Jmp.toNoun_mk, siteN_mk, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, genNoun_fold, blob_fold]; done))) | (exfalso; contradiction) | (link_rw («s5/trim-trace-hints/$/^0/$/^0».link lib) (first | assumption | rfl | prove_fits! | prove_fits_door! | prove_fits | (simp [nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^0/$/^1».link lib) (first | assumption | rfl | exact (rfl : _ = listNoun Jmp.toNoun [_, _]) | exact (rfl : _ = listNoun Jmp.toNoun [_]) | exact (rfl : _ = listNoun Jmp.toNoun []) | prove_fits! | prove_fits_door! | prove_fits | (intro stk1 keep1 r1 h1 gul1 tr1; first | (apply_assumption <;> (first | assumption | rfl)) | ((link_rec (first | assumption | rfl)); rfl)))) | (change minkR lib gul tr (C Hoon.urnBattery _) Hoon.urnBattery = _; link_rw (urnWalk_link lib blocks _ _ _) (first | rfl | (intro k v hk gul1 tr1; exact «s5/trim-trace-hints/$/^0/$/^2».link lib k v _ _ _ hl2 _ _ _ _ _ (by prove_fits!) rfl rfl rfl rfl rfl gul1 tr1))) | (link_peek <;> (try link_norm [listNoun, Blob.toNoun, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, unitNoun_link_some, ↓finQuietW_fold, finQuietW_val, kGas_link, flag, finQuiet_clq, finQuiet_eqq, finQuiet_brn, finQuiet_brz, finQuiet_hop, finQuiet_jmp, finQuiet_jmf, finQuiet_jsp, finQuiet_jsf, finQuiet_don, finQuiet_dox, finQuiet_bom, finQuiet_lti, formula12, gasInT_link, formula13, getBy_link, getByT_link, formula18, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, Blob.toNoun, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, unitNoun_link_some, ↓finQuietW_fold, finQuietW_val, kGas_link, flag, finQuiet_clq, finQuiet_eqq, finQuiet_brn, finQuiet_brz, finQuiet_hop, finQuiet_jmp, finQuiet_jmf, finQuiet_jsp, finQuiet_jsf, finQuiet_don, finQuiet_dox, finQuiet_bom, finQuiet_lti, formula12, gasInT_link, formula13, getBy_link, getByT_link, formula18, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Blob.toNoun, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, unitNoun_link_some, ↓finQuietW_fold, finQuietW_val, kGas_link, flag, finQuiet_clq, finQuiet_eqq, finQuiet_brn, finQuiet_brz, finQuiet_hop, finQuiet_jmp, finQuiet_jmf, finQuiet_jsp, finQuiet_jsf, finQuiet_don, finQuiet_dox, finQuiet_bom, finQuiet_lti, formula12, gasInT_link, formula13, getBy_link, getByT_link, formula18, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Blob.toNoun, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, unitNoun_link_some, ↓finQuietW_fold, finQuietW_val, kGas_link, flag, finQuiet_clq, finQuiet_eqq, finQuiet_brn, finQuiet_brz, finQuiet_hop, finQuiet_jmp, finQuiet_jmf, finQuiet_jsp, finQuiet_jsf, finQuiet_don, finQuiet_dox, finQuiet_bom, finQuiet_lti, formula12, gasInT_link, formula13, getBy_link, getByT_link, formula18, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
