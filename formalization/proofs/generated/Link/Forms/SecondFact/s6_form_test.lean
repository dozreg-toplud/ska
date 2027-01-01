import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_form_know

/-
Table `Forms`, arm `s6/form-test/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/form-test/$` knows of the context of its gate. -/
noncomputable abbrev form_test_context : Knowledge := Knowledge.slotP store [true, true] «s6/form-test/$».row.k

theorem form_test_formula : store.env «s6/form-test/$».row.f = formula9 := bell9_formula

theorem form_test_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-test/$».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «s6/form-test/$».nomm := form_test_formula ▸ «s6/form-test/$».runs_nomm lib gul t hx

/-- **The second fact of `+form-test`** (generated): on the gate with the sample `[nomm sub]`, the Nock of the pill is `formTest`. -/
theorem «s6/form-test».link (lib : Lib) {ctx : Noun} (hctx : fits store form_test_context ctx) (nomm : Nomm) (sub : ProdForm) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, formTest nomm sub = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C (C nomm.toNoun sub.toNoun) ctx)) formula9 = some (Tone.zero (C r.1.toNoun r.2.toNoun)) := by
  link_no_info (
  have h_know1 := fun (c : Noun) (hc : fits store form_know_context c) (h1 : slot? 131071 c = some Pill.layer1) (axe : Nat) (f r : ProdForm) (h : formKnow axe f true = some r) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula8 (C (C (A axe) (C f.toNoun (A 0))) c)) formula8 = some (Tone.zero r.toNoun) from «s6/form-know».link lib hc axe f true h1 r h gul tr)
  unfold formTest; intro r he gul tr
  all_goals (try rw [form_test_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/form-test/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, unitNoun_link_none, unitNoun_link_some, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/form-test/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, unitNoun_link_none, unitNoun_link_some, slotLit] | (link_rw («s6/form-know».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw (h_know1) (first | assumption | prove_fits! | prove_fits_door! | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, unitNoun_link_none, unitNoun_link_some, slotLit]) <;> try link_simp [«s6/form-test/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, unitNoun_link_none, unitNoun_link_some, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, unitNoun_link_none, unitNoun_link_some, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, unitNoun_link_none, unitNoun_link_some, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, unitNoun_link_none, unitNoun_link_some, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
