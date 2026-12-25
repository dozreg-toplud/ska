import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_1_0
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_1_1
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_1_2
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_1_3

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_walk_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s5/trim-trace-hints/$/^1/$».row.k

theorem trim_trace_hints_walk_formula : store.env «s5/trim-trace-hints/$/^1/$».row.f = formula15 := bell15_formula

theorem trim_trace_hints_walk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$».row.k x) :
    minkR lib gul t x formula15 = nommG lib gul t x «s5/trim-trace-hints/$/^1/$».nomm := trim_trace_hints_walk_formula ▸ «s5/trim-trace-hints/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `walk` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`uns out blocks topo rev` any nouns that are their encodings, where the model `walkC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^1».link (lib : Lib) {ctx tb ts tg : Noun} (uns : KSet) (out : KOut) (blocks : TreapMap Hoon.mugF Blob) (topo : List Nat) (rev : TreapMap Hoon.mugF (List Nat)) (hl2 : slot? 131071 ctx = some Pill.layer2) (hl1 : slot? 262143 ctx = some Pill.layer1) (hk_tb : fits store (Knowledge.slotP store [true, true, false, false] «s5/trim-trace-hints/$/^1/$».row.k) tb) (hk_ts : fits store (Knowledge.slotP store [true, true, false, true, false] «s5/trim-trace-hints/$/^1/$».row.k) ts) (hk_tg : fits store (Knowledge.slotP store [true, true, false, true, true] «s5/trim-trace-hints/$/^1/$».row.k) tg) :
    ∀ (rs : FinMap Opt.TKey Unit) (x_uns x_out x_blocks x_topo x_rev : Noun),
      fits store trim_trace_hints_walk_context ctx → walkC blocks rev topo out uns = some rs →
      x_uns = (Ana.Treap.setNoun uns) → x_out = (HoonMap.toNoun (Ana.Treap.toNoun (M := FinMap) A) out) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) → x_topo = (listNoun A topo) → x_rev = (HoonMap.toNoun (listNoun A) rev) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula15 (C (C x_uns x_out) (C (C tb (C ts tg)) (C formula16 (C (C x_blocks (C x_topo x_rev)) ctx))))) formula15
        = some (Tone.zero (Ana.Treap.setNoun rs)) := by
  link_no_info (
  fun_induction walkC blocks rev topo out uns <;> intro rs x_uns x_out x_blocks x_topo x_rev hctx he hx_uns hx_out hx_blocks hx_topo hx_rev gul tr <;> subst hx_uns hx_out hx_blocks hx_topo hx_rev
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [trim_trace_hints_walk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Blob.toNoun, getJaO_link, formula33, formula34, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula35, formula36, formula37, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Blob.toNoun, getJaO_link, formula33, formula34, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula35, formula36, formula37, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^1/$/^2».link lib) (first | assumption | prove_fits | rfl | (simp [tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^1/$/^3».link lib) (first | assumption | prove_fits | rfl | (simp [Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, Jmp.toNoun_mk, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, genNoun_fold, blob_fold]; done))) | (link_rw (turnT_link lib A (Ana.Treap.toNoun (M := FinMap) A) _) (first | rfl | (intro x hx gul1 tr1; exact «s5/trim-trace-hints/$/^1/$/^0».link lib x _ (by simp [nock_exec, *]) _ _ (by prove_fits!) rfl rfl gul1 tr1))) | (link_rw (roll_link lib (pn := Ana.Treap.toNoun (M := FinMap) A) (toN := Ana.Treap.toNoun (M := FinMap) A) (gf := fun (m acc : KCnt) => some (joinT m acc)) (I := fun _ => True) (hr := openT_roll _)) (first | rfl | trivial | exact (fm_toNoun_empty A).symm | (intro _ _ _ _ _; trivial) | (intro p hp s s1 hs h gul1 tr1; cases h; exact «s5/trim-trace-hints/$/^1/$/^1».link lib p s (by simp [nock_exec, *]) (by simp [nock_exec, *]) _ _ (by prove_fits!) rfl rfl gul1 tr1))) | (link_rw («s5/trim-trace-hints/$/^1/$/^2».link lib keyBuntT) (first | assumption | rfl | prove_fits! | prove_fits | prove_fits_door!)) | (link_rw (ruleK_link lib _ _ _) (first | link_kernel_rfl | (simp [nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^1/$/^3».link lib _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (first | assumption | rfl | prove_fits! | prove_fits_door! | prove_fits | (simp [nock_exec, *]; done) | (intro out1 uns1 r1 h1 gul1 tr1; (link_rec (first | assumption | rfl)); rfl))) | (link_peek <;> (try link_norm [listNoun, Blob.toNoun, getJaO_link, formula33, formula34, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula35, formula36, formula37, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Blob.toNoun, getJaO_link, formula33, formula34, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula35, formula36, formula37, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Blob.toNoun, getJaO_link, formula33, formula34, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula35, formula36, formula37, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Blob.toNoun, getJaO_link, formula33, formula34, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula35, formula36, formula37, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
