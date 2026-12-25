import proofs.generated.Link.DifJu.SecondFact.Common

/-
Table `DifJu`, arm `s8/dif-ju/$/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.DifJu
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/dif-ju/$/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev dif_ju_step_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true] «s8/dif-ju/$/$/^0/$».row.k

theorem dif_ju_step_formula : store.env «s8/dif-ju/$/$/^0/$».row.f = formula0 := bell0_formula

theorem dif_ju_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/dif-ju/$/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s8/dif-ju/$/$/^0/$».nomm := dif_ju_step_formula ▸ «s8/dif-ju/$/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+dif-ju`** (generated), in the call form: on its subject with the variables
`p q acc b` any nouns that are their encodings, where the model `difJuStepN` returns, the Nock of the pill returns its value. -/
theorem «s8/dif-ju/$/$/^0».link (lib : Lib) {ctx i0 c0 abat a0 : Noun} (p : Noun) (q : FinMap Noun Unit) (acc : FinMap Noun (FinMap Noun Unit)) (b : FinMap Noun (FinMap Noun Unit)) (hl2 : slot? 8191 ctx = some Pill.layer2) (hk_abat : fits store (Knowledge.slotP store [true, true, true, true, true, true, false] «s8/dif-ju/$/$/^0/$».row.k) abat) :
    ∀ (x_p x_q x_acc x_b : Noun),
      fits store dif_ju_step_context ctx →
      x_p = p → x_q = (Ana.Treap.setNoun q) → x_acc = (Ana.Treap.toNoun Ana.Treap.setNoun acc) → x_b = (Ana.Treap.toNoun Ana.Treap.setNoun b) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C (C x_p x_q) x_acc) (C i0 (C c0 (C formula1 (C x_b (C abat (C a0 ctx)))))))) formula0
        = some (Tone.zero (Ana.Treap.toNoun Ana.Treap.setNoun (difJuStepN p q acc b))) := by
  link_no_info (
  intro x_p x_q x_acc x_b hctx hx_p hx_q hx_acc hx_b gul tr; subst hx_p hx_q hx_acc hx_b; unfold difJuStepN
  all_goals (try rw [dif_ju_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/dif-ju/$/$/^0/$».nomm, formula0_fold, formula1_fold, difJuStepN, getJuPg_link, difInN_link, putByN_link, nil_eq_setNoun, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, difInT_link, formula4, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/dif-ju/$/$/^0/$».nomm, formula0_fold, formula1_fold, difJuStepN, getJuPg_link, difInN_link, putByN_link, nil_eq_setNoun, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, difInT_link, formula4, putBy_link, putByT_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [difJuStepN, getJuPg_link, difInN_link, putByN_link, nil_eq_setNoun, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, difInT_link, formula4, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s8/dif-ju/$/$/^0/$».nomm, formula0_fold, formula1_fold, difJuStepN, getJuPg_link, difInN_link, putByN_link, nil_eq_setNoun, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, difInT_link, formula4, putBy_link, putByT_link, slotLit]) | link_context | link_split_if | (link_stuck [difJuStepN, getJuPg_link, difInN_link, putByN_link, nil_eq_setNoun, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, difInT_link, formula4, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [difJuStepN, getJuPg_link, difInN_link, putByN_link, nil_eq_setNoun, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, difInT_link, formula4, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.DifJu
end Link
end Formalization
