import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_4_0
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_4_1

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^4/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^4/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_nested_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^4/$».row.k

theorem trim_trace_hints_nested_formula : store.env «s5/trim-trace-hints/$/^4/$».row.f = formula9 := bell9_formula

theorem trim_trace_hints_nested_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^4/$».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «s5/trim-trace-hints/$/^4/$».nomm := trim_trace_hints_nested_formula ▸ «s5/trim-trace-hints/$/^4/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `nested` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`stk blocks topo opened uns` any nouns that are their encodings, where the model `nestedC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^4».link (lib : Lib) {ctx dk dc sopn suns tb ts tg srev : Noun} (stk : KStk) (blocks : TreapMap Hoon.mugF Blob) (topo : List Nat) (opened uns : KSet) (hl2 : slot? 131071 ctx = some Pill.layer2) (hk_dk : fits store (Knowledge.slotP store [true, true, false, true, false] «s5/trim-trace-hints/$/^4/$».row.k) dk) (hk_dc : fits store (Knowledge.slotP store [true, true, false, true, true, true, true] «s5/trim-trace-hints/$/^4/$».row.k) dc) (hk_tb : fits store (Knowledge.slotP store [true, true, true, true, true, false, false] «s5/trim-trace-hints/$/^4/$».row.k) tb) (hk_ts : fits store (Knowledge.slotP store [true, true, true, true, true, false, true, false] «s5/trim-trace-hints/$/^4/$».row.k) ts) (hk_tg : fits store (Knowledge.slotP store [true, true, true, true, true, false, true, true] «s5/trim-trace-hints/$/^4/$».row.k) tg) (h_frames : ∀ (g : List (Option Opt.TKey)) (body : List Pole) (sb stop sstk sgs gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C (listNoun (unitNoun tkeyNoun) g) (listNoun Pole.toNoun body)) (C sb (C stop (C formula9 (C sstk (C (C formula2 (C dk (C (Ana.Treap.setNoun opened) (C (Ana.Treap.setNoun uns) dc)))) (C sopn (C suns (C (C tb (C ts tg)) (C formula16 (C sgs ctx)))))))))))) formula7 = some (Tone.zero (unitNoun (listNoun (unitNoun tkeyNoun)) (framesT uns opened body g)))) :
    ∀ (x_stk x_blocks x_topo x_opened x_uns : Noun),
      fits store trim_trace_hints_nested_context ctx →
      x_stk = (HoonMap.toNoun (listNoun (unitNoun tkeyNoun)) stk) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) → x_topo = (listNoun A topo) → x_opened = (Ana.Treap.setNoun opened) → x_uns = (Ana.Treap.setNoun uns) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C x_stk (C (C formula2 (C dk (C x_opened (C x_uns dc)))) (C sopn (C suns (C (C tb (C ts tg)) (C formula16 (C (C x_blocks (C x_topo srev)) ctx)))))))) formula9
        = some (Tone.zero (flag (nestedC uns opened blocks topo stk))) := by
  link_no_info (
  fun_induction nestedC uns opened blocks topo stk <;> intro x_stk x_blocks x_topo x_opened x_uns hctx hx_stk hx_blocks hx_topo hx_opened hx_uns gul tr <;> subst hx_stk hx_blocks hx_topo hx_opened hx_uns
  all_goals (try rw [trim_trace_hints_nested_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^4/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, formula23, getBy_link, getByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^4/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, formula23, getBy_link, getByT_link, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/trim-trace-hints/$/^4/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, nock_exec, *]; done))) | (link_rw («s5/trim-trace-hints/$/^4/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, genNoun_fold, blob_fold]; done))) | (rw [h_frames]) | (exfalso; contradiction) | (simp only [unitNoun_link_some]; link_rw («s5/trim-trace-hints/$/^4/$/^1».link lib) (first | assumption | rfl | exact (rfl : _ = listNoun Jmp.toNoun [_, _]) | exact (rfl : _ = listNoun Jmp.toNoun [_]) | exact (rfl : _ = listNoun Jmp.toNoun []) | prove_fits! | prove_fits_door! | prove_fits | (intro stk1 gul1 tr1; first | (apply_assumption <;> (first | assumption | rfl)) | ((link_rec (first | assumption | rfl)); rfl)))) | (link_peek <;> (try link_norm [listNoun, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, formula23, getBy_link, getByT_link, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^4/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, formula23, getBy_link, getByT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, formula23, getBy_link, getByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, listNoun_nil_link, getJmpsH, unitNoun_link_none, formula23, getBy_link, getByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
