import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_4_0

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^4/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/switch-chains/$/^4/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_plain_of_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true] «s5/switch-chains/$/^4/$».row.k

theorem switch_chains_plain_of_formula : store.env «s5/switch-chains/$/^4/$».row.f = formula16 := bell16_formula

theorem switch_chains_plain_of_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^4/$».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «s5/switch-chains/$/^4/$».nomm := switch_chains_plain_of_formula ▸ «s5/switch-chains/$/^4/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `plain-of` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`p uses blocks t0` any nouns that are their encodings, where the model `plainOfU` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^4».link (lib : Lib) {ctx schain stest srev stt sgate : Noun} (p : Nat) (uses : TreapMap Hoon.mugF Nat) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) (hl1 : slot? 262143 ctx = some Pill.layer1) (hk_schain : fits store (Knowledge.slotP store [true, true, false] «s5/switch-chains/$/^4/$».row.k) schain) (hk_stest : fits store (Knowledge.slotP store [true, true, true, false] «s5/switch-chains/$/^4/$».row.k) stest) (hk_sgate : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, false] «s5/switch-chains/$/^4/$».row.k) sgate) :
    ∀ (rs : Option SkaModel.Opt.SPlain) (x_p x_uses x_blocks x_t0 : Noun),
      fits store switch_chains_plain_of_context ctx → plainOfU (useCnt uses) blocks p = some rs →
      x_p = (A p) → x_uses = (HoonMap.toNoun A uses) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) → x_t0 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C x_p (C schain (C stest (C x_uses (C srev (C (C x_t0 stt) (C sgate (C x_blocks ctx))))))))) formula16
        = some (Tone.zero (unitNoun swPlainN rs)) := by
  link_no_info (
  intro rs x_p x_uses x_blocks x_t0 hctx he hx_p hx_uses hx_blocks hx_t0 gul tr; subst hx_p hx_uses hx_blocks hx_t0; unfold plainOfU at he
  all_goals (
    obtain ⟨⟨par, body, fin⟩, hb, rfl⟩ := plainOfU_cases he
    clear he
    cases fin
    case' eqq l r z o => rcases hm : SkaModel.Opt.immInto l r body with _ | ⟨c | ⟨ca, cb⟩, md⟩)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [switch_chains_plain_of_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^4/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, unitNoun_link_none, unitNoun_link_some, swPlainN, plainTl, plainImm, twoEq, useCnt, blob_open, bex_link, lth_link, gutBy_link, gut_enc, listNoun_eq_nil_any, nil_eq_listNoun_any, Jmp.toNoun_mk, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, formula35, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula47, formula49, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^4/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, unitNoun_link_none, unitNoun_link_some, swPlainN, plainTl, plainImm, twoEq, useCnt, blob_open, bex_link, lth_link, gutBy_link, gut_enc, listNoun_eq_nil_any, nil_eq_listNoun_any, Jmp.toNoun_mk, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, formula35, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula47, formula49, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/switch-chains/$/^4/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw («s5/switch-chains/$/^4/$/^0».link lib) (first | assumption | rfl | prove_fits! | prove_fits_door!)) | (link_peek <;> (try link_norm [unitNoun_link_none, unitNoun_link_some, swPlainN, plainTl, plainImm, twoEq, useCnt, blob_open, bex_link, lth_link, gutBy_link, gut_enc, listNoun_eq_nil_any, nil_eq_listNoun_any, Jmp.toNoun_mk, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, formula35, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula47, formula49, slotLit]) <;> try link_simp [«s5/switch-chains/$/^4/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, unitNoun_link_none, unitNoun_link_some, swPlainN, plainTl, plainImm, twoEq, useCnt, blob_open, bex_link, lth_link, gutBy_link, gut_enc, listNoun_eq_nil_any, nil_eq_listNoun_any, Jmp.toNoun_mk, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, formula35, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula47, formula49, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [unitNoun_link_none, unitNoun_link_some, swPlainN, plainTl, plainImm, twoEq, useCnt, blob_open, bex_link, lth_link, gutBy_link, gut_enc, listNoun_eq_nil_any, nil_eq_listNoun_any, Jmp.toNoun_mk, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, formula35, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula47, formula49, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, swPlainN, plainTl, plainImm, twoEq, useCnt, blob_open, bex_link, lth_link, gutBy_link, gut_enc, listNoun_eq_nil_any, nil_eq_listNoun_any, Jmp.toNoun_mk, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, formula35, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula47, formula49, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
