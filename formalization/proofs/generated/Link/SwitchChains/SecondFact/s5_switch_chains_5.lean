import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_4

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^5/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/switch-chains/$/^5/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_plains_of_context : Knowledge := Knowledge.slotP store [true, true, false, true, true, true, true, true, true, true, true, true] «s5/switch-chains/$/^5/$».row.k

theorem switch_chains_plains_of_formula : store.env «s5/switch-chains/$/^5/$».row.f = formula18 := bell18_formula

theorem switch_chains_plains_of_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^5/$».row.k x) :
    minkR lib gul t x formula18 = nommG lib gul t x «s5/switch-chains/$/^5/$».nomm := switch_chains_plains_of_formula ▸ «s5/switch-chains/$/^5/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `plains-of` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`p uses rev blocks t0 t1` any nouns that are their encodings, where the model `plainsOfU` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^5».link (lib : Lib) {ctx spp schain stest srev0 stt0 sgate schain1 stest1 stt : Noun} (n p : Nat) (uses : TreapMap Hoon.mugF Nat) (rev : TreapMap Hoon.mugF (List Nat)) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) (hl1 : slot? 262143 ctx = some Pill.layer1) (hk_spp : fits store (Knowledge.slotP store [true, true, false, true, false] «s5/switch-chains/$/^5/$».row.k) spp) (hk_schain : fits store (Knowledge.slotP store [true, true, false, true, true, false] «s5/switch-chains/$/^5/$».row.k) schain) (hk_stest : fits store (Knowledge.slotP store [true, true, false, true, true, true, false] «s5/switch-chains/$/^5/$».row.k) stest) (hk_sgate : fits store (Knowledge.slotP store [true, true, false, true, true, true, true, true, true, true, false] «s5/switch-chains/$/^5/$».row.k) sgate) (hk_schain1 : fits store (Knowledge.slotP store [true, true, true, false] «s5/switch-chains/$/^5/$».row.k) schain1) (hk_stest1 : fits store (Knowledge.slotP store [true, true, true, true, false] «s5/switch-chains/$/^5/$».row.k) stest1) :
    ∀ (rs : List (Nat × SkaModel.Opt.SPlain)) (x_p x_uses x_rev x_blocks x_t0 x_t1 : Noun),
      fits store switch_chains_plains_of_context ctx → plainsOfU (useCnt uses) blocks rev n p = some rs →
      x_p = (A p) → x_uses = (HoonMap.toNoun A uses) → x_rev = (HoonMap.toNoun (listNoun A) rev) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) → x_t0 = (A 0) → x_t1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula18 (C x_p (C (C formula16 (C spp (C schain (C stest (C x_uses (C srev0 (C (C x_t1 stt0) (C sgate (C x_blocks ctx))))))))) (C schain1 (C stest1 (C x_uses (C x_rev (C (C x_t0 stt) (C sgate (C x_blocks ctx)))))))))) formula18
        = some (Tone.zero (listNoun (fun x => (C (A x.1) (swPlainN x.2))) rs)) := by
  link_no_info (
  intro rs x_p x_uses x_rev x_blocks x_t0 x_t1 hctx he hx_p hx_uses hx_rev hx_blocks hx_t0 hx_t1 gul tr; subst hx_p hx_uses hx_rev hx_blocks hx_t0 hx_t1; unfold plainsOfU at he
  all_goals (
    obtain he2 := (plainsOfU.eq_def (useCnt uses) blocks rev n p).trans he
    clear he
    induction n generalizing p rs gul tr
    case zero => simp [plainsOfU] at he2
    rename_i n ih
    rcases plainsOfU_cases he2 with ⟨h1, rfl⟩ | ⟨t, ⟨par, body, fin⟩, tl, h1, h2, rfl, ⟨h3, rfl⟩ | ⟨h3, h4 | ⟨x, y, bt, h4⟩ | ⟨op, h4, h9⟩, rfl⟩ | ⟨h3, ⟨m, d, h4⟩, h5, rfl⟩ | ⟨h3, ⟨m, d, h4⟩, h5, h6, rfl⟩ | ⟨h3, ⟨m, d, h4⟩, h5, t2, h6, ⟨h7, rfl⟩ | ⟨h7, h8⟩⟩⟩
    all_goals clear he2
    all_goals (try dsimp only at h3)
    all_goals (try dsimp only at h4)
    all_goals (try subst h3)
    all_goals (try subst h4)
    all_goals (try (cases op <;> cases h9)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [switch_chains_plains_of_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^5/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula31_fold, formula2_fold_nested, listNoun, swPlainN, unitNoun_link_none, unitNoun_link_some, blob_open, isImm1, listNoun_eq_nil_any, nil_eq_listNoun_any, listNoun_eq_one, one_eq_listNoun, getJaO_link, SkaModel.Opt.getJa, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^5/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula31_fold, formula2_fold_nested, listNoun, swPlainN, unitNoun_link_none, unitNoun_link_some, blob_open, isImm1, listNoun_eq_nil_any, nil_eq_listNoun_any, listNoun_eq_one, one_eq_listNoun, getJaO_link, SkaModel.Opt.getJa, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/switch-chains/$/^4».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw («s5/switch-chains/$/^4».link lib (p := p)) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rw («s5/switch-chains/$/^4».link lib (p := t.miss)) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [listNoun, swPlainN, unitNoun_link_none, unitNoun_link_some, blob_open, isImm1, listNoun_eq_nil_any, nil_eq_listNoun_any, listNoun_eq_one, one_eq_listNoun, getJaO_link, SkaModel.Opt.getJa, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]) <;> try link_simp [«s5/switch-chains/$/^5/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula31_fold, formula2_fold_nested, listNoun, swPlainN, unitNoun_link_none, unitNoun_link_some, blob_open, isImm1, listNoun_eq_nil_any, nil_eq_listNoun_any, listNoun_eq_one, one_eq_listNoun, getJaO_link, SkaModel.Opt.getJa, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [listNoun, swPlainN, unitNoun_link_none, unitNoun_link_some, blob_open, isImm1, listNoun_eq_nil_any, nil_eq_listNoun_any, listNoun_eq_one, one_eq_listNoun, getJaO_link, SkaModel.Opt.getJa, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, swPlainN, unitNoun_link_none, unitNoun_link_some, blob_open, isImm1, listNoun_eq_nil_any, nil_eq_listNoun_any, listNoun_eq_one, one_eq_listNoun, getJaO_link, SkaModel.Opt.getJa, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
