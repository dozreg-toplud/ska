import proofs.generated.Link.SwitchChains.SecondFact.Common

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^6/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/switch-chains/$/^6/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_case_lt_context : Knowledge := Knowledge.slotP store [true, true] «s5/switch-chains/$/^6/$/^0/$/^0/$».row.k

theorem switch_chains_case_lt_formula : store.env «s5/switch-chains/$/^6/$/^0/$/^0/$».row.f = formula13 := bell13_formula

theorem switch_chains_case_lt_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^6/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s5/switch-chains/$/^6/$/^0/$/^0/$».nomm := switch_chains_case_lt_formula ▸ «s5/switch-chains/$/^6/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `case-lt` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`a b` any nouns that are their encodings, where the model `caseLtC` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^6/$/^0/$/^0».link (lib : Lib) {ctx : Noun} (a : SkaModel.Opt.SCase) (b : SkaModel.Opt.SCase) (hl1 : slot? 2147483647 ctx = some Pill.layer1) :
    ∀ (x_a x_b : Noun),
      fits store switch_chains_case_lt_context ctx →
      x_a = (swCaseN a) → x_b = (swCaseN b) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C (C x_a x_b) ctx)) formula13
        = some (Tone.zero (flag (caseLtC a b))) := by
  link_no_info (
  intro x_a x_b hctx hx_a hx_b gul tr; subst hx_a hx_b; unfold caseLtC
  all_goals (try rw [switch_chains_case_lt_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^6/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, swCaseN, caseLtC, formula48, lth_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^6/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, swCaseN, caseLtC, formula48, lth_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [swCaseN, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [swCaseN, caseLtC, formula48, lth_link, slotLit]) <;> try link_simp [«s5/switch-chains/$/^6/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, swCaseN, caseLtC, formula48, lth_link, slotLit]) | link_context | link_split_if | (link_stuck [swCaseN, caseLtC, formula48, lth_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [swCaseN, caseLtC, formula48, lth_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
