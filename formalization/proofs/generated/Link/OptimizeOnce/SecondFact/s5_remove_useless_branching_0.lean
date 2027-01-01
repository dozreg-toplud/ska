import proofs.generated.Link.OptimizeOnce.SecondFact.Common

/-
Table `OptimizeOnce`, arm `s5/remove-useless-branching/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.OptimizeOnce
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-useless-branching/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev remove_useless_branching_blk_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/remove-useless-branching/$/^0/$».row.k

theorem remove_useless_branching_blk_formula : store.env «s5/remove-useless-branching/$/^0/$».row.f = formula10 := bell10_formula

theorem remove_useless_branching_blk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-useless-branching/$/^0/$».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «s5/remove-useless-branching/$/^0/$».nomm := remove_useless_branching_blk_formula ▸ «s5/remove-useless-branching/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `blk` of `+remove-useless-branching`** (generated), in the call form: on its subject with the variables
`o b changed new blocks` any nouns that are their encodings, where the model `rubG` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-useless-branching/$/^0».link (lib : Lib) {ctx : Noun} (o : Nat) (b : Blob) (changed : Bool) (new : TreapMap Hoon.mugF Blob) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : Bool × TreapMap Hoon.mugF Blob) (x_o x_b x_changed x_new x_blocks : Noun),
      fits store remove_useless_branching_blk_context ctx → rubG blocks o b changed new = some rs →
      x_o = (A o) → x_b = b.toNoun → x_changed = (flag changed) → x_new = (HoonMap.toNoun Blob.toNoun new) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C (C (C x_o x_b) (C x_changed x_new)) (C formula11 (C x_blocks ctx)))) formula10
        = some (Tone.zero (C (flag rs.1) (HoonMap.toNoun Blob.toNoun rs.2))) := by
  link_no_info (
  intro rs x_o x_b x_changed x_new x_blocks hctx he hx_o hx_b hx_changed hx_new hx_blocks gul tr; subst hx_o hx_b hx_changed hx_new hx_blocks; unfold rubG at he
  all_goals (
    obtain ⟨par, body, fin⟩ := b; cases changed <;> rcases fin with ⟨s, ⟨za, zt⟩, ⟨oa, ot⟩⟩ | ⟨l, r, ⟨za, zt⟩, ⟨oa, ot⟩⟩ | ⟨s, ⟨za, zt⟩, ⟨oa, ot⟩⟩ | ⟨s, ⟨za, zt⟩, ⟨oa, ot⟩⟩ | ⟨⟨a, t⟩⟩ | _ | _ | _ | _ | _ | _ | _ <;> (try simp only [Option.some.injEq] at he) <;> first | (subst he; skip) | (rcases rub2_cases he with ⟨rfl, rfl, nz, hz, no, ho, ⟨rfl, rfl⟩ | ⟨hne, rfl⟩⟩ <;> clear he))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [remove_useless_branching_blk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-useless-branching/$/^0/$».nomm, «row41/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula18_fold, formula20_fold, formula41_fold, formula2_fold_nested, flag, blob_open, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, listNoun_eq_nil_any, nil_eq_listNoun_any, Blob.toNoun_inj_iff, formula27, formula44, putBy_link, putByT_link, formula55, weld_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-useless-branching/$/^0/$».nomm, «row41/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula18_fold, formula20_fold, formula41_fold, formula2_fold_nested, flag, blob_open, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, listNoun_eq_nil_any, nil_eq_listNoun_any, Blob.toNoun_inj_iff, formula27, formula44, putBy_link, putByT_link, formula55, weld_link, slotLit] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (weldP_link lib) (weld_poles)) | (link_rw (putBlob_link lib) (blob_fin)) | (link_peek <;> (try link_norm [flag, blob_open, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, listNoun_eq_nil_any, nil_eq_listNoun_any, Blob.toNoun_inj_iff, formula27, formula44, putBy_link, putByT_link, formula55, weld_link, slotLit]) <;> try link_simp [«s5/remove-useless-branching/$/^0/$».nomm, «row41/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula18_fold, formula20_fold, formula41_fold, formula2_fold_nested, flag, blob_open, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, listNoun_eq_nil_any, nil_eq_listNoun_any, Blob.toNoun_inj_iff, formula27, formula44, putBy_link, putByT_link, formula55, weld_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [flag, blob_open, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, listNoun_eq_nil_any, nil_eq_listNoun_any, Blob.toNoun_inj_iff, formula27, formula44, putBy_link, putByT_link, formula55, weld_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [flag, blob_open, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, listNoun_eq_nil_any, nil_eq_listNoun_any, Blob.toNoun_inj_iff, formula27, formula44, putBy_link, putByT_link, formula55, weld_link, slotLit]))
  all_goals (try grind)
  )

end Gen.OptimizeOnce
end Link
end Formalization
