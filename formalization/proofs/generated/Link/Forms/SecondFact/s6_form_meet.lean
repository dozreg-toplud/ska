import proofs.generated.Link.Forms.SecondFact.Common

/-
Table `Forms`, arm `s6/form-meet/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/form-meet/$` knows of the context of its gate. -/
noncomputable abbrev form_meet_context : Knowledge := Knowledge.slotP store [true, true] «s6/form-meet/$».row.k

theorem form_meet_formula : store.env «s6/form-meet/$».row.f = formula0 := bell0_formula

theorem form_meet_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-meet/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/form-meet/$».nomm := form_meet_formula ▸ «s6/form-meet/$».runs_nomm lib gul t hx

/-- **The second fact of `+form-meet`** (generated): on the gate with the sample `[a b d]`, the Nock of the pill is `formMeet`. -/
theorem «s6/form-meet».link (lib : Lib) {ctx : Noun} (hctx : fits store form_meet_context ctx) (a : ProdForm) (b : ProdForm) (d : Nat) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C a.toNoun (C b.toNoun (A d))) ctx)) formula0
      = some (Tone.zero (formMeet a b d).toNoun) := by
  link_no_info (
  (induction d generalizing a b with | zero => ?_ | succ d ih => ?_) <;> (try (have ih_kk := fun x y => ih (ProdForm.k x) (ProdForm.k y); have ih_kr := fun x g => ih (ProdForm.k x) g; have ih_rk := fun g y => ih g (ProdForm.k y); simp only [ProdForm.toNoun, Tag.formK] at ih_kk ih_kr ih_rk)) <;> rcases a with _ | _ | _ | (_ | _) | _ | _ <;> rcases b with _ | _ | _ | (_ | _) | _ | _ <;> rw [formMeet] <;> (try simp only [formAtom, formHalf, formMade, formPair, reduceCtorEq, ProdForm.k.injEq, ProdForm.c.injEq, ProdForm.n.injEq, Noun.atom.injEq, Noun.cell.injEq, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and, Bool.false_eq_true, or_self, or_false, or_true, false_or, true_or, ↓reduceIte]) <;> intros; intros
  all_goals (try link_norm [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, ProdForm.toNoun_inj_iff, formula29, slotLit])
  all_goals (try rw [form_meet_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/form-meet/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, ProdForm.toNoun_inj_iff, formula29, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/form-meet/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, ProdForm.toNoun_inj_iff, formula29, slotLit] | (link_rw (dec_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, ProdForm.toNoun_inj_iff, formula29, slotLit]) <;> try link_simp [«s6/form-meet/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, ProdForm.toNoun_inj_iff, formula29, slotLit]) | link_context | link_split_if | (link_stuck [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, ProdForm.toNoun_inj_iff, formula29, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, ProdForm.toNoun_inj_iff, formula29, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
