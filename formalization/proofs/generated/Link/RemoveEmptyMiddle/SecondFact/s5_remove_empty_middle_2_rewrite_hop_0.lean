import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveEmptyMiddle
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev rewrite_hop_test_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row.k

theorem rewrite_hop_test_formula : store.env «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row.f = formula2 := bell2_formula

theorem rewrite_hop_test_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm := rewrite_hop_test_formula ▸ «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `test` of `+rewrite-hop`** (generated), in the call form: on its subject with the variables
`p jargs there` any nouns that are their encodings, where the model `rdTestT` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0».link (lib : Lib) {ctx snex : Noun} (rd : FinMap Nat (FinMap Nat Unit)) (p : Nat) (jargs : List (Option Nat)) (there : Nat) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hrd : slot? 6 ctx = some (jugN rd)) :
    ∀ (x_p x_jargs x_there : Noun),
      fits store rewrite_hop_test_context ctx →
      x_p = (A p) → x_jargs = (listNoun (unitNoun A) jargs) → x_there = (A there) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C x_p (C snex (C formula5 (C (C x_jargs x_there) ctx))))) formula2
        = some (Tone.zero (flag (rdTestT rd p there))) := by
  link_no_info (
  intro x_p x_jargs x_there hctx hx_p hx_jargs hx_there gul tr; subst hx_p hx_jargs hx_there; unfold rdTestT
  all_goals (try rw [rewrite_hop_test_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, getJuA_link, delInA_link, rdTest_if, rdTest_tap, formula17, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula18, delInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, getJuA_link, delInA_link, rdTest_if, rdTest_tap, formula17, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula18, delInT_link, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, getJuA_link, delInA_link, rdTest_if, rdTest_tap, formula17, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula18, delInT_link, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, getJuA_link, delInA_link, rdTest_if, rdTest_tap, formula17, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula18, delInT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, getJuA_link, delInA_link, rdTest_if, rdTest_tap, formula17, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula18, delInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, getJuA_link, delInA_link, rdTest_if, rdTest_tap, formula17, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula18, delInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
