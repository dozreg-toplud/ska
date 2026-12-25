import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_2
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_5
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_4_0
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_4
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_1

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

theorem trim_trace_hints_formula : store.env «s5/trim-trace-hints/$».row.f = formula16 := bell16_formula

theorem trim_trace_hints_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «s5/trim-trace-hints/$».nomm := trim_trace_hints_formula ▸ «s5/trim-trace-hints/$».runs_nomm lib gul t hx

/-- **The second fact of `+trim-trace-hints`** (generated): on the gate with the sample `[blocks topo rev]`, the Nock of the pill is `trimGuardT`. -/
theorem «s5/trim-trace-hints».link (lib : Lib) {ctx : Noun} (hctx : fits store trim_trace_hints_context ctx) (blocks : TreapMap Hoon.mugF Blob) (topo : List Nat) (rev : TreapMap Hoon.mugF (List Nat)) (hl2 : slot? 131071 ctx = some Pill.layer2) (hl1 : slot? 262143 ctx = some Pill.layer1) :
    ∀ r, trimGuardT blocks topo rev = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (C (HoonMap.toNoun Blob.toNoun blocks) (C (listNoun A topo) (HoonMap.toNoun (listNoun A) rev))) ctx)) formula16 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  link_no_info (
  intro r he gul tr; rw [trimGuardT_C] at he; obtain ⟨uns, hw, rfl⟩ := Option.map_eq_some_iff.1 he; clear he; intros
  all_goals (try rw [trim_trace_hints_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula24, putBy_link, putByT_link, formula38, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula24, putBy_link, putByT_link, formula38, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/trim-trace-hints/$/^4».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^1».link lib Ana.Treap.empty HoonMap.empty blocks topo rev) (first | assumption | rfl | exact kset_empty.symm | exact (HoonMap.toNoun_empty _).symm | prove_fits! | prove_fits_door! | prove_fits | (simp [nock_exec, *]; done))) | (link_rw (repByK_link lib Blob.toNoun Ana.Treap.setNoun (fun (k : Nat) (s : KSet) => some (openedStepT blocks k s)) (fun _ => True) (hr := openedT_rep blocks)) (first | rfl | trivial | exact kset_empty.symm | (intro _ _ _ _ _; trivial) | (intro k v hk s s2 hi h gul1 tr1; cases h; rw [openedStepT_get hk]; exact «s5/trim-trace-hints/$/^2».link lib v s hl2 (by prove_fits!) (by prove_fits!) (by prove_fits!) _ _ (by prove_fits!) rfl rfl gul1 tr1))) | (link_rw («s5/trim-trace-hints/$/^4».link lib (HoonMap.put HoonMap.empty 0 []) blocks topo (openedT blocks) uns) (first | assumption | rfl | prove_fits! | prove_fits_door! | prove_fits | (simp [nock_exec, *]; done) | (intro g body sb stop sstk sgs gul1 tr1; rw [← framesC_eq]; exact «s5/trim-trace-hints/$/^4/$/^0».link lib g body (openedT blocks) uns hl2 (by simp [nock_exec, *]) (by prove_fits!) (by prove_fits!) (by prove_fits!) (by prove_fits!) (by prove_fits!) _ _ _ _ (by prove_fits!) rfl rfl rfl rfl gul1 tr1))) | (change minkR lib gul tr (C Pill.by.run.battery _) Pill.by.run.battery = _; link_rw (runBy_link lib Blob.toNoun Blob.toNoun (trimBlobT uns (openedT blocks)) (u := trimRunT blocks uns (openedT blocks)) (hu := trimRunT_get blocks uns (openedT blocks))) (first | rfl | (intro k v hk gul1 tr1; exact «s5/trim-trace-hints/$/^5».link lib v (openedT blocks) uns hl2 (by simp [nock_exec, *]) (by prove_fits!) (by prove_fits!) (by prove_fits!) (by prove_fits!) (by prove_fits!) _ _ _ (by prove_fits!) rfl rfl rfl gul1 tr1))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula24, putBy_link, putByT_link, formula38, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula24, putBy_link, putByT_link, formula38, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula24, putBy_link, putByT_link, formula38, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula24, putBy_link, putByT_link, formula38, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, stkInit_link, HoonMap.toNoun_empty, flag, formula24, putBy_link, putByT_link, formula38, slotLit]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s5/trim-trace-hints/$/^4/$/^1/$ s5/trim-trace-hints/$/^4/$ s5/trim-trace-hints/$/^1/$/^3/$

end Gen.TrimTraceHints
end Link
end Formalization
