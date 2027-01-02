import proofs.generated.Link.Forms.SecondFact.Common

/-
Table `Forms`, arm `s6/rets-form/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Forms
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/rets-form/$` knows of the context of its gate. -/
noncomputable abbrev rets_form_context : Knowledge := Knowledge.slotP store [true, true] «s6/rets-form/$».row.k

theorem rets_form_formula : store.env «s6/rets-form/$».row.f = formula5 := bell5_formula

theorem rets_form_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-form/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s6/rets-form/$».nomm := rets_form_formula ▸ «s6/rets-form/$».runs_nomm lib gul t hx

/-- **The second fact of `+rets-form`** (generated): on the gate with the sample `[r_]`, the Nock of the pill is `retsForm`. -/
theorem «s6/rets-form».link (lib : Lib) {ctx : Noun} (hctx : fits store rets_form_context ctx) (r_ : Rets) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C r_.toNoun ctx)) formula5
      = some (Tone.zero (retsForm r_).toNoun) := by
  link_no_info (
  fun_induction retsForm r_ <;> intros
  all_goals (try link_norm [Rets.toNoun, Tag.formC, ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN])
  all_goals (try rw [rets_form_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-form/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Rets.toNoun, Tag.formC, ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-form/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Rets.toNoun, Tag.formC, ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN] | (link_peek <;> (try link_norm [Rets.toNoun, Tag.formC, ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN]) <;> try link_simp [«s6/rets-form/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Rets.toNoun, Tag.formC, ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN]) | link_context | link_split_if | (link_stuck [Rets.toNoun, Tag.formC, ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Rets.toNoun, Tag.formC, ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
