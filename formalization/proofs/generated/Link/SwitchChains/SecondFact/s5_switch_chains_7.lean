import proofs.generated.Link.SwitchChains.SecondFact.Common

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^7/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SwitchChains
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/switch-chains/$/^7/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_tree_context : Knowledge := Knowledge.slotP store [true, true] «s5/switch-chains/$/^7/$».row.k

theorem switch_chains_tree_formula : store.env «s5/switch-chains/$/^7/$».row.f = formula21 := bell21_formula

theorem switch_chains_tree_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^7/$».row.k x) :
    minkR lib gul t x formula21 = nommG lib gul t x «s5/switch-chains/$/^7/$».nomm := switch_chains_tree_formula ▸ «s5/switch-chains/$/^7/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `tree` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`cas d mis ids out` any nouns that are their encodings, where the model `SkaModel.Opt.stree` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^7».link (lib : Lib) {ctx : Noun} (d mis n : Nat) (cas : List SkaModel.Opt.SCase) (ids : List Nat) (out : TreapMap Hoon.mugF Blob) (hl2 : slot? 134217727 ctx = some Pill.layer2) (hl1 : slot? 268435455 ctx = some Pill.layer1) :
    ∀ (rs : List Pole × Termin × List Nat × TreapMap Hoon.mugF Blob) (x_cas x_d x_mis x_ids x_out : Noun),
      fits store switch_chains_tree_context ctx → SkaModel.Opt.stree (Map := TreapMap Hoon.mugF) d mis n cas ids out = some rs →
      x_cas = (listNoun swCaseN cas) → x_d = (A d) → x_mis = (A mis) → x_ids = (listNoun A ids) → x_out = (HoonMap.toNoun Blob.toNoun out) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C (C x_cas (C x_d (C x_mis (C x_ids x_out)))) ctx)) formula21
        = some (Tone.zero (C (listNoun Pole.toNoun rs.1) (C rs.2.1.toNoun (C (listNoun A rs.2.2.1) (HoonMap.toNoun Blob.toNoun rs.2.2.2))))) := by
  link_no_info (
  fun_induction SkaModel.Opt.stree (Map := TreapMap Hoon.mugF) d mis n cas ids out <;> intro rs x_cas x_d x_mis x_ids x_out hctx he hx_cas hx_d hx_mis hx_ids hx_out gul tr <;> subst hx_cas hx_d hx_mis hx_ids hx_out
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [switch_chains_tree_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^7/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, swCaseN, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, Pole.toNoun_imm, Tag.imm, formula43, putBy_link, putByT_link, formula51, lent_link, formula52, formula53, slag_link, formula54, scag_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^7/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, swCaseN, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, Pole.toNoun_imm, Tag.imm, formula43, putBy_link, putByT_link, formula51, lent_link, formula52, formula53, slag_link, formula54, scag_link, slotLit] | (link_rw (div_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, swCaseN, genNoun_fold, blob_fold]; done))) | (link_rw (putBlobNil_link lib) (first | rfl | with_reducible rfl | blob_fin)) | (link_peek <;> (try link_norm [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, swCaseN, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, Pole.toNoun_imm, Tag.imm, formula43, putBy_link, putByT_link, formula51, lent_link, formula52, formula53, slag_link, formula54, scag_link, slotLit]) <;> try link_simp [«s5/switch-chains/$/^7/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, swCaseN, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, Pole.toNoun_imm, Tag.imm, formula43, putBy_link, putByT_link, formula51, lent_link, formula52, formula53, slag_link, formula54, scag_link, slotLit]) | link_context | link_split_if | (link_stuck [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, swCaseN, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, Pole.toNoun_imm, Tag.imm, formula43, putBy_link, putByT_link, formula51, lent_link, formula52, formula53, slag_link, formula54, scag_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, swCaseN, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, Pole.toNoun_imm, Tag.imm, formula43, putBy_link, putByT_link, formula51, lent_link, formula52, formula53, slag_link, formula54, scag_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
