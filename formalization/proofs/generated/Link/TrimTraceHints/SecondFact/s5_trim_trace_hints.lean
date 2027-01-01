import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_0

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_context : Knowledge := Knowledge.slotP store [true, true] «s5/trim-trace-hints/$».row.k

theorem trim_trace_hints_formula : store.env «s5/trim-trace-hints/$».row.f = formula8 := bell8_formula

theorem trim_trace_hints_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s5/trim-trace-hints/$».nomm := trim_trace_hints_formula ▸ «s5/trim-trace-hints/$».runs_nomm lib gul t hx

/-- **The second fact of `+trim-trace-hints`** (generated): on the gate with the sample `[blocks topo]`, the Nock of the pill is `trimGateT`. -/
theorem «s5/trim-trace-hints».link (lib : Lib) {ctx : Noun} (hctx : fits store trim_trace_hints_context ctx) (blocks : TreapMap Hoon.mugF Blob) (topo : List Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, trimGateT blocks topo = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C (C (HoonMap.toNoun Blob.toNoun blocks) (listNoun A topo)) ctx)) formula8 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  link_no_info (
  intro r he gul tr; unfold trimGateT at he; intros
  all_goals (try rw [trim_trace_hints_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula11, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula11, putBy_link, putByT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/trim-trace-hints/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^0».link lib topo kEmpty eEmpty (HoonMap.put HoonMap.empty 0 []) blocks) (first | assumption | rfl | exact kset_empty.symm | exact kends_empty.symm | prove_fits! | prove_fits_door! | prove_fits | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula11, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula17_fold, formula8_fold, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula11, putBy_link, putByT_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula11, putBy_link, putByT_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula11, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula11, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s5/trim-trace-hints/$/^0/$/^1/$

end Gen.TrimTraceHints
end Link
end Formalization
