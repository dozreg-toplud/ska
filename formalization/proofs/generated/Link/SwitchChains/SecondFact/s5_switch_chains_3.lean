import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_2

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^3/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/switch-chains/$/^3/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_chain_of_context : Knowledge := Knowledge.slotP store [true, true, false, true, true, true, true, true, true, true] «s5/switch-chains/$/^3/$».row.k

theorem switch_chains_chain_of_formula : store.env «s5/switch-chains/$/^3/$».row.f = formula17 := bell17_formula

theorem switch_chains_chain_of_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^3/$».row.k x) :
    minkR lib gul t x formula17 = nommG lib gul t x «s5/switch-chains/$/^3/$».nomm := switch_chains_chain_of_formula ▸ «s5/switch-chains/$/^3/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `chain-of` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`p uses rev blocks t0 t1` any nouns that are their encodings, where the model `chainOfU` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^3».link (lib : Lib) {ctx s2 stt1 sgate stt : Noun} (n p : Nat) (uses : TreapMap Hoon.mugF Nat) (rev : TreapMap Hoon.mugF (List Nat)) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) (hl1 : slot? 262143 ctx = some Pill.layer1) (hk_s2 : fits store (Knowledge.slotP store [true, true, false, true, false] «s5/switch-chains/$/^3/$».row.k) s2) (hk_sgate : fits store (Knowledge.slotP store [true, true, false, true, true, true, true, true, false] «s5/switch-chains/$/^3/$».row.k) sgate) :
    ∀ (rs : List SkaModel.Opt.STest) (x_p x_uses x_rev x_blocks x_t0 x_t1 : Noun),
      fits store switch_chains_chain_of_context ctx → chainOfU (useCnt uses) blocks rev n p = some rs →
      x_p = (A p) → x_uses = (HoonMap.toNoun A uses) → x_rev = (HoonMap.toNoun (listNoun A) rev) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) → x_t0 = (A 0) → x_t1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula17 (C x_p (C (C formula15 (C s2 (C x_uses (C x_rev (C (C x_t1 stt1) (C sgate (C x_blocks ctx))))))) (C x_uses (C x_rev (C (C x_t0 stt) (C sgate (C x_blocks ctx)))))))) formula17
        = some (Tone.zero (listNoun swTestN rs)) := by
  link_no_info (
  intro rs x_p x_uses x_rev x_blocks x_t0 x_t1 hctx he hx_p hx_uses hx_rev hx_blocks hx_t0 hx_t1 gul tr; subst hx_p hx_uses hx_rev hx_blocks hx_t0 hx_t1; unfold chainOfU at he
  all_goals (
    obtain he2 := (chainOfU.eq_def (useCnt uses) blocks rev n p).trans he
    clear he
    induction n generalizing p rs gul tr
    case zero => simp [chainOfU] at he2
    rename_i n ih
    rcases chainOfU_cases he2 with ⟨h1, rfl⟩ | ⟨t, h1, ⟨par, body, fin⟩, h2, ⟨h3, rfl⟩ | ⟨h3, h4, ⟨hq, rfl⟩ | ⟨h5 | h5, ⟨h6, rfl⟩ | ⟨t2, h6, ⟨h7, rfl⟩ | ⟨h7, rest, h8, rfl⟩⟩⟩⟩⟩
    all_goals clear he2
    all_goals (try dsimp only at h3)
    all_goals (try dsimp only at h4)
    all_goals (try subst h3)
    all_goals (try subst h4)
    all_goals (try (cases par <;> cases body <;> first | (exact absurd (And.intro rfl rfl) h3) | clear h3))
    all_goals (try simp only [SkaModel.Opt.getJa, not_or] at hq)
    all_goals (try simp only [SkaModel.Opt.getJa] at h5))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [switch_chains_chain_of_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^3/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swTestN, swapEq, unitNoun_link_none, unitNoun_link_some, blob_open, getJaO_link, SkaModel.Opt.getJa, listNoun_eq_two, two_eq_listNoun, listNoun_nil_link, listNoun_eq_nil_any, nil_eq_listNoun_any, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^3/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swTestN, swapEq, unitNoun_link_none, unitNoun_link_some, blob_open, getJaO_link, SkaModel.Opt.getJa, listNoun_eq_two, two_eq_listNoun, listNoun_nil_link, listNoun_eq_nil_any, nil_eq_listNoun_any, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/switch-chains/$/^2».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw («s5/switch-chains/$/^2».link lib (p := p)) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rw («s5/switch-chains/$/^2».link lib (p := t.miss)) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [listNoun, swTestN, swapEq, unitNoun_link_none, unitNoun_link_some, blob_open, getJaO_link, SkaModel.Opt.getJa, listNoun_eq_two, two_eq_listNoun, listNoun_nil_link, listNoun_eq_nil_any, nil_eq_listNoun_any, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]) <;> try link_simp [«s5/switch-chains/$/^3/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swTestN, swapEq, unitNoun_link_none, unitNoun_link_some, blob_open, getJaO_link, SkaModel.Opt.getJa, listNoun_eq_two, two_eq_listNoun, listNoun_nil_link, listNoun_eq_nil_any, nil_eq_listNoun_any, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [listNoun, swTestN, swapEq, unitNoun_link_none, unitNoun_link_some, blob_open, getJaO_link, SkaModel.Opt.getJa, listNoun_eq_two, two_eq_listNoun, listNoun_nil_link, listNoun_eq_nil_any, nil_eq_listNoun_any, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, swTestN, swapEq, unitNoun_link_none, unitNoun_link_some, blob_open, getJaO_link, SkaModel.Opt.getJa, listNoun_eq_two, two_eq_listNoun, listNoun_nil_link, listNoun_eq_nil_any, nil_eq_listNoun_any, formula35, formula49, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
