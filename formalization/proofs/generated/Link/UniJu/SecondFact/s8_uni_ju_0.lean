import proofs.generated.Link.UniJu.SecondFact.Common

/-
Table `UniJu`, arm `s8/uni-ju/$/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.UniJu
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/uni-ju/$/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev uni_ju_step_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s8/uni-ju/$/$/^0/$».row.k

theorem uni_ju_step_formula : store.env «s8/uni-ju/$/$/^0/$».row.f = formula0 := bell0_formula

theorem uni_ju_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/uni-ju/$/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s8/uni-ju/$/$/^0/$».nomm := uni_ju_step_formula ▸ «s8/uni-ju/$/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+uni-ju`** (generated), in the call form: on its subject with the variables
`p q a` any nouns that are their encodings, where the model `uniJuStep` returns, the Nock of the pill returns its value. -/
theorem «s8/uni-ju/$/$/^0».link (lib : Lib) {ctx b0 ubat a0 : Noun} (p : Noun) (q : FinMap Noun Unit) (a : FinMap Noun (FinMap Noun Unit)) (hl2 : slot? 8191 ctx = some Pill.layer2) (hk_ubat : fits store (Knowledge.slotP store [true, true, true, true, false] «s8/uni-ju/$/$/^0/$».row.k) ubat) :
    ∀ (x_p x_q x_a : Noun),
      fits store uni_ju_step_context ctx →
      x_p = p → x_q = (Ana.Treap.setNoun q) → x_a = (Ana.Treap.toNoun Ana.Treap.setNoun a) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C (C x_p x_q) x_a) (C formula1 (C b0 (C ubat (C a0 ctx)))))) formula0
        = some (Tone.zero (Ana.Treap.toNoun Ana.Treap.setNoun (uniJuStep p q a))) := by
  link_no_info (
  intro x_p x_q x_a hctx hx_p hx_q hx_a gul tr; subst hx_p hx_q hx_a; unfold uniJuStep
  all_goals (try rw [uni_ju_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/uni-ju/$/$/^0/$».nomm, formula0_fold, formula1_fold, uniJuStep, getJuPg_link, uniInN_link, putByN_link, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, uniIn_link, formula4, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/uni-ju/$/$/^0/$».nomm, formula0_fold, formula1_fold, uniJuStep, getJuPg_link, uniInN_link, putByN_link, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, uniIn_link, formula4, putBy_link, putByT_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [uniJuStep, getJuPg_link, uniInN_link, putByN_link, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, uniIn_link, formula4, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s8/uni-ju/$/$/^0/$».nomm, formula0_fold, formula1_fold, uniJuStep, getJuPg_link, uniInN_link, putByN_link, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, uniIn_link, formula4, putBy_link, putByT_link, slotLit]) | link_context | link_split_if | (link_stuck [uniJuStep, getJuPg_link, uniInN_link, putByN_link, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, uniIn_link, formula4, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [uniJuStep, getJuPg_link, uniInN_link, putByN_link, formula2, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula3, uniIn_link, formula4, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.UniJu
end Link
end Formalization
