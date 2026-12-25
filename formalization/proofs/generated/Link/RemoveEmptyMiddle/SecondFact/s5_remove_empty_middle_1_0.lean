import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^1/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/remove-empty-middle/$/^1/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev remove_empty_middle_put_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s5/remove-empty-middle/$/^1/$/^0/$».row.k

theorem remove_empty_middle_put_formula : store.env «s5/remove-empty-middle/$/^1/$/^0/$».row.f = formula11 := bell11_formula

theorem remove_empty_middle_put_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «s5/remove-empty-middle/$/^1/$/^0/$».nomm := remove_empty_middle_put_formula ▸ «s5/remove-empty-middle/$/^1/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `put` of `+remove-empty-middle`** (generated), in the call form: on its subject with the variables
`r acc o` any nouns that are their encodings, where the model `putJuB` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-empty-middle/$/^1/$/^0».link (lib : Lib) {ctx sb sacc sblk : Noun} (r : Nat) (acc : FinMap Nat (FinMap Nat Unit)) (o : Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (x_r x_acc x_o : Noun),
      fits store remove_empty_middle_put_context ctx →
      x_r = (A r) → x_acc = (jugN acc) → x_o = (A o) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula11 (C (C x_r x_acc) (C formula13 (C (C (C x_o sb) sacc) (C formula14 (C sblk ctx)))))) formula11
        = some (Tone.zero (jugN (putJuB acc r o))) := by
  link_no_info (
  intro x_r x_acc x_o hctx hx_r hx_acc hx_o gul tr; subst hx_r hx_acc hx_o; unfold putJuB
  all_goals (try rw [remove_empty_middle_put_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^1/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, putJuA_link, putJuB, formula27, putJuT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^1/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, putJuA_link, putJuB, formula27, putJuT_link, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [putJuA_link, putJuB, formula27, putJuT_link, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^1/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, putJuA_link, putJuB, formula27, putJuT_link, slotLit]) | link_context | link_split_if | (link_stuck [putJuA_link, putJuB, formula27, putJuT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [putJuA_link, putJuB, formula27, putJuT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
