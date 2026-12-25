import proofs.generated.Link.SwitchChains.SecondFact.Common

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^9/$/^7/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/switch-chains/$/^9/$/^7/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_fresh_ids_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true] «s5/switch-chains/$/^9/$/^7/$».row.k

theorem switch_chains_fresh_ids_formula : store.env «s5/switch-chains/$/^9/$/^7/$».row.f = formula24 := bell24_formula

theorem switch_chains_fresh_ids_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^9/$/^7/$».row.k x) :
    minkR lib gul t x formula24 = nommG lib gul t x «s5/switch-chains/$/^9/$/^7/$».nomm := switch_chains_fresh_ids_formula ▸ «s5/switch-chains/$/^9/$/^7/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `fresh-ids` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`ids ned nex` any nouns that are their encodings, where the model `freshIdsC` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^9/$/^7».link (lib : Lib) {ctx scas sold smis sd sps scs swalk : Noun} (f : Nat) (ids : List Nat) (ned : Nat) (nex : Nat) (hl2 : slot? 1073741823 ctx = some Pill.layer2) (hl1 : slot? 2147483647 ctx = some Pill.layer1) (hk_swalk : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, false] «s5/switch-chains/$/^9/$/^7/$».row.k) swalk) :
    ∀ (rs : List Nat × Nat) (x_ids x_ned x_nex : Noun),
      fits store switch_chains_fresh_ids_context ctx → freshIdsC f ids ned nex = some rs →
      x_ids = (listNoun A ids) → x_ned = (A ned) → x_nex = (A nex) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula24 (C x_ids (C x_ned (C scas (C sold (C smis (C sd (C sps (C scs (C swalk (C x_nex ctx))))))))))) formula24
        = some (Tone.zero (C (listNoun A rs.1) (A rs.2))) := by
  link_no_info (
  fun_induction freshIdsC f ids ned nex <;> intro rs x_ids x_ned x_nex hctx he hx_ids hx_ned hx_nex gul tr <;> subst hx_ids hx_ned hx_nex
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [switch_chains_fresh_ids_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^9/$/^7/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, formula47, gte_link, formula52, lent_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^9/$/^7/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, formula47, gte_link, formula52, lent_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, formula47, gte_link, formula52, lent_link, slotLit]) <;> try link_simp [«s5/switch-chains/$/^9/$/^7/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, formula47, gte_link, formula52, lent_link, slotLit]) | link_context | link_split_if | (link_stuck [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, formula47, gte_link, formula52, lent_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, formula47, gte_link, formula52, lent_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
