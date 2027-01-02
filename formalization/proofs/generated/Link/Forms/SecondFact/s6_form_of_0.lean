import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_form_meet
import proofs.generated.Link.Forms.SecondFact.s6_form_slot
import proofs.generated.Link.Forms.SecondFact.s6_form_edit
import proofs.generated.Link.Forms.SecondFact.s6_rets_form
import proofs.generated.Link.Forms.SecondFact.s6_form_know
import proofs.generated.Link.Forms.SecondFact.s6_form_test

/-
Table `Forms`, arm `s6/form-of/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/form-of/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev form_of_walk_context : Knowledge := Knowledge.slotP store [true, true, true] «s6/form-of/$/^0/$».row.k

theorem form_of_walk_formula : store.env «s6/form-of/$/^0/$».row.f = formula10 := bell10_formula

theorem form_of_walk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-of/$/^0/$».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «s6/form-of/$/^0/$».nomm := form_of_walk_formula ▸ «s6/form-of/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `walk` of `+form-of`** (generated), in the call form: on its subject with the variables
`nomm sub scc loc ext` any nouns that are their encodings, where the model `formGo` returns, the Nock of the pill returns its value. -/
theorem «s6/form-of/$/^0».link (lib : Lib) {ctx : Noun} (nomm : Nomm) (sub : ProdForm) (scc : FinMap Bell Unit) (loc : FinMap Bell ProdForm) (ext : FinMap Bell Rets) (hl2 : slot? 65535 ctx = some Pill.layer2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (rs : ProdForm × ProdForm) (x_nomm x_sub x_scc x_loc x_ext : Noun),
      fits store form_of_walk_context ctx → formGo (Total.tapKeys scc) (Ana.Treap.get loc) (Ana.Treap.get ext) nomm sub = some rs →
      x_nomm = nomm.toNoun → x_sub = sub.toNoun → x_scc = (FinMap.setNoun scc) → x_loc = (FinMap.toNoun ProdForm.toNoun loc) → x_ext = (FinMap.toNoun Rets.toNoun ext) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C formula11 (C (C x_nomm (C x_sub (C x_scc (C x_loc x_ext)))) ctx))) formula10
        = some (Tone.zero (C rs.1.toNoun rs.2.toNoun)) := by
  link_no_info (
  fun_induction formGo (Total.tapKeys scc) (Ana.Treap.get loc) (Ana.Treap.get ext) nomm sub <;> intro rs x_nomm x_sub x_scc x_loc x_ext hctx he hx_nomm hx_sub hx_scc hx_loc hx_ext gul tr <;> subst hx_nomm hx_sub hx_scc hx_loc hx_ext
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    have h_know0 := fun (c : Noun) (hc : fits store form_know_context c) (h1 : slot? 131071 c = some Pill.layer1) (axe : Nat) (f r : ProdForm) (h : formKnow axe f false = some r) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula8 (C (C (A axe) (C f.toNoun (A 1))) c)) formula8 = some (Tone.zero r.toNoun) from «s6/form-know».link lib hc axe f false h1 r h gul tr)
    (try (
      have h_form_meet : ∀ (a : ProdForm) (b : ProdForm) (d : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C a.toNoun (C b.toNoun (A d))) ctx)) formula0
              = some (Tone.zero (formMeet a b d).toNoun) :=
          fun a b d gul tr => «s6/form-meet».link lib (ctx := ctx) (by prove_fits!) a b d (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [ProdForm.toNoun_inj_iff] at h_form_meet)
      skip))
    (try (
      have h_rets_form : ∀ (r_ : Rets) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C r_.toNoun ctx)) formula5
              = some (Tone.zero (retsForm r_).toNoun) :=
          fun r_ gul tr => «s6/rets-form».link lib (ctx := ctx) (by prove_fits!) r_  gul tr
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [form_of_walk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/form-of/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formCall, mem_tapKeys_has, gutTop_form, gutNil_rets, gutByB_link, hasInS_link, formDepth, unitNoun_link_none, unitNoun_link_some, formula41, hasIn_link, hasInT_link, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/form-of/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formCall, mem_tapKeys_has, gutTop_form, gutNil_rets, gutByB_link, hasInS_link, formDepth, unitNoun_link_none, unitNoun_link_some, formula41, hasIn_link, hasInT_link, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit] | (link_rw («s6/form-meet».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw («s6/form-slot».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw («s6/form-edit».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw («s6/rets-form».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Rets.toNoun, Tag.formC, nock_exec, *]; done))) | (link_rw («s6/form-know».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw («s6/form-test».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, genNoun_fold, blob_fold]; done))) | (cases ‹ProdForm × ProdForm›) | (cases ‹Option (Bell × Option Noun × SiteK)›) | (cases ‹Bell × Option Noun × SiteK›) | (cases ‹Option Noun × SiteK›) | (cases ‹Option Noun›) | (link_rw (h_know0) (first | assumption | prove_fits! | prove_fits_door! | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formCall, mem_tapKeys_has, gutTop_form, gutNil_rets, gutByB_link, hasInS_link, formDepth, unitNoun_link_none, unitNoun_link_some, formula41, hasIn_link, hasInT_link, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) <;> try link_simp [«s6/form-of/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formCall, mem_tapKeys_has, gutTop_form, gutNil_rets, gutByB_link, hasInS_link, formDepth, unitNoun_link_none, unitNoun_link_some, formula41, hasIn_link, hasInT_link, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formCall, mem_tapKeys_has, gutTop_form, gutNil_rets, gutByB_link, hasInS_link, formDepth, unitNoun_link_none, unitNoun_link_some, formula41, hasIn_link, hasInT_link, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, formCall, mem_tapKeys_has, gutTop_form, gutNil_rets, gutByB_link, hasInS_link, formDepth, unitNoun_link_none, unitNoun_link_some, formula41, hasIn_link, hasInT_link, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
