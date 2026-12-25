import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_6_0

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^6/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/switch-chains/$/^6/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_cases_context : Knowledge := Knowledge.slotP store [true, true] «s5/switch-chains/$/^6/$».row.k

theorem switch_chains_cases_formula : store.env «s5/switch-chains/$/^6/$».row.f = formula20 := bell20_formula

theorem switch_chains_cases_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^6/$».row.k x) :
    minkR lib gul t x formula20 = nommG lib gul t x «s5/switch-chains/$/^6/$».nomm := switch_chains_cases_formula ▸ «s5/switch-chains/$/^6/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `cases` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`ces` any nouns that are their encodings, where the model `casesC` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^6».link (lib : Lib) {ctx : Noun} (ces : List SkaModel.Opt.SCase) (hl2 : slot? 67108863 ctx = some Pill.layer2) (hl1 : slot? 134217727 ctx = some Pill.layer1) :
    ∀ (x_ces : Noun),
      fits store switch_chains_cases_context ctx →
      x_ces = (listNoun swCaseN ces) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula20 (C x_ces ctx)) formula20
        = some (Tone.zero (listNoun swCaseN (casesC S ces))) := by
  link_no_info (
  intro x_ces hctx hx_ces gul tr; subst hx_ces; unfold casesC
  all_goals (try rw [switch_chains_cases_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^6/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swCaseN, casesC, HoonSet.toNoun_empty, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^6/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swCaseN, casesC, HoonSet.toNoun_empty, slotLit] | (link_rw («s5/switch-chains/$/^6/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, swCaseN, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, swCaseN, genNoun_fold, blob_fold]; done))) | (link_rw («s5/switch-chains/$/^6/$/^0».link lib ces (HoonSet.empty : S) [] hl2 hl1 (A 0) (A 0) (listNoun swCaseN ces)) (first | assumption | rfl | prove_fits! | (simp [HoonSet.toNoun_empty, listNoun]; done))) | (link_peek <;> (try link_norm [listNoun, swCaseN, casesC, HoonSet.toNoun_empty, slotLit]) <;> try link_simp [«s5/switch-chains/$/^6/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swCaseN, casesC, HoonSet.toNoun_empty, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, swCaseN, casesC, HoonSet.toNoun_empty, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, swCaseN, casesC, HoonSet.toNoun_empty, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
