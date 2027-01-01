import proofs.generated.Link.Forms.SecondFact.Common

/-
Table `Forms`, arm `s6/form-edit/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/form-edit/$` knows of the context of its gate. -/
noncomputable abbrev form_edit_context : Knowledge := Knowledge.slotP store [true, true] «s6/form-edit/$».row.k

theorem form_edit_formula : store.env «s6/form-edit/$».row.f = formula2 := bell2_formula

theorem form_edit_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-edit/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s6/form-edit/$».nomm := form_edit_formula ▸ «s6/form-edit/$».runs_nomm lib gul t hx

/-- **The second fact of `+form-edit`** (generated): on the gate with the sample `[axe don rec]`, the Nock of the pill is `formEdit`. -/
theorem «s6/form-edit».link (lib : Lib) {ctx : Noun} (hctx : fits store form_edit_context ctx) (axe : Nat) (don : ProdForm) (rec : ProdForm) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, formEdit axe don rec = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C (A axe) (C don.toNoun rec.toNoun)) ctx)) formula2 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have hcap36 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
        minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula36 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
      rw [← Compiler.capF_eq_cap, show formula36 = Pill.cap.battery by kernel_rfl]
      exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
  have hmas37 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
        minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula37 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
      obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
      rw [← Compiler.masF_eq_mas, show formula37 = Pill.mas.battery by kernel_rfl]
      exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h)
  fun_induction formEdit axe don rec <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [form_edit_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/form-edit/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formHalf, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/form-edit/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formHalf, slotLit] | (simp (disch := omega) [hcap36, hmas37, *]) | (link_peek <;> (try link_norm [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formHalf, slotLit]) <;> try link_simp [«s6/form-edit/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formHalf, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formHalf, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formHalf, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formHalf, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
