import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_0_1_0

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^0/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^0/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_jumps_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^0/$/^1/$».row.k

theorem trim_trace_hints_jumps_formula : store.env «s5/trim-trace-hints/$/^0/$/^1/$».row.f = formula4 := bell4_formula

theorem trim_trace_hints_jumps_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^1/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^1/$».nomm := trim_trace_hints_jumps_formula ▸ «s5/trim-trace-hints/$/^0/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `jumps` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`jumps g walk keep ends stk blocks` any nouns that are their encodings, where the model `jumpsC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^0/$/^1».link (lib : Lib) {ctx send sb stop so stopo : Noun} (jumps : List Jmp) (g : List (Nat × Nat)) (walk : List Nat) (keep : KSet) (ends : KEnds) (stk : KStk) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) (hrec : ∀ (stk1 : KStk) (keep1 : KSet) (r : TreapMap Hoon.mugF Blob), walkC blocks walk stk1 keep1 ends = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (listNoun A walk) (C (C (ksetN keep1) (kendsN ends)) (C (HoonMap.toNoun (listNoun siteN) stk1) (C formula8 (C (C (HoonMap.toNoun Blob.toNoun blocks) stopo) ctx)))))) formula7 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) :
    ∀ (rs : TreapMap Hoon.mugF Blob) (x_jumps x_g x_walk x_keep x_ends x_stk x_blocks : Noun),
      fits store trim_trace_hints_jumps_context ctx → jumpsC blocks (fun stk1 keep1 => walkC blocks walk stk1 keep1 ends) g jumps stk keep = some rs →
      x_jumps = (listNoun Jmp.toNoun jumps) → x_g = (listNoun siteN g) → x_walk = (listNoun A walk) → x_keep = (ksetN keep) → x_ends = (kendsN ends) → x_stk = (HoonMap.toNoun (listNoun siteN) stk) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C x_jumps (C x_g (C send (C sb (C stop (C formula7 (C (C so x_walk) (C (C x_keep x_ends) (C x_stk (C formula8 (C (C x_blocks stopo) ctx)))))))))))) formula4
        = some (Tone.zero (HoonMap.toNoun Blob.toNoun rs)) := by
  link_no_info (
  fun_induction jumpsC blocks (fun stk1 keep1 => walkC blocks walk stk1 keep1 ends) g jumps stk keep <;> intro rs x_jumps x_g x_walk x_keep x_ends x_stk x_blocks hctx he hx_jumps hx_g hx_walk hx_keep hx_ends hx_stk hx_blocks gul tr <;> subst hx_jumps hx_g hx_walk hx_keep hx_ends hx_stk hx_blocks
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [trim_trace_hints_jumps_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^0/$/^1/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, listNoun, Jmp.toNoun_mk, siteN_mk, lent_link, flag, unitNoun_link_none, unitNoun_link_some, formula12, putBy_link, putByT_link, formula14, getBy_link, getByT_link, formula15, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^0/$/^1/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, listNoun, Jmp.toNoun_mk, siteN_mk, lent_link, flag, unitNoun_link_none, unitNoun_link_some, formula12, putBy_link, putByT_link, formula14, getBy_link, getByT_link, formula15, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/trim-trace-hints/$/^0/$/^1/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, siteN_mk, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, Jmp.toNoun_mk, siteN_mk, genNoun_fold, blob_fold]; done))) | (link_rw (hrec) (first | assumption | rfl)) | (link_rw («s5/trim-trace-hints/$/^0/$/^1/$/^0».link lib) (first | assumption | rfl | prove_fits! | prove_fits_door! | prove_fits | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [listNoun, Jmp.toNoun_mk, siteN_mk, lent_link, flag, unitNoun_link_none, unitNoun_link_some, formula12, putBy_link, putByT_link, formula14, getBy_link, getByT_link, formula15, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^0/$/^1/$».nomm, «row9/».nomm, formula0_fold, formula9_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula7_fold, formula5_fold, formula6_fold, formula18_fold, formula8_fold, listNoun, Jmp.toNoun_mk, siteN_mk, lent_link, flag, unitNoun_link_none, unitNoun_link_some, formula12, putBy_link, putByT_link, formula14, getBy_link, getByT_link, formula15, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Jmp.toNoun_mk, siteN_mk, lent_link, flag, unitNoun_link_none, unitNoun_link_some, formula12, putBy_link, putByT_link, formula14, getBy_link, getByT_link, formula15, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Jmp.toNoun_mk, siteN_mk, lent_link, flag, unitNoun_link_none, unitNoun_link_some, formula12, putBy_link, putByT_link, formula14, getBy_link, getByT_link, formula15, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
