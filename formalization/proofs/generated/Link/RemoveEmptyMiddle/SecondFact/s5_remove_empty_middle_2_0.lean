import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_2_rewrite_hop
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_2_rewrite_jump

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^2/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/remove-empty-middle/$/^2/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev remove_empty_middle_main_context : Knowledge := Knowledge.slotP store [true, true] «s5/remove-empty-middle/$/^2/$/^0/$».row.k

theorem remove_empty_middle_main_formula : store.env «s5/remove-empty-middle/$/^2/$/^0/$».row.f = formula7 := bell7_formula

theorem remove_empty_middle_main_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/$/^0/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s5/remove-empty-middle/$/^2/$/^0/$».nomm := remove_empty_middle_main_formula ▸ «s5/remove-empty-middle/$/^2/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `main` of `+remove-empty-middle`** (generated), in the call form: on its subject with the variables
`o b changed new` any nouns that are their encodings, where the model `middleStepL` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-empty-middle/$/^2/$/^0».link (lib : Lib) {ctx : Noun} (bl : TreapMap Hoon.mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) (fuel : Nat) (o : Nat) (b : Blob) (changed : Bool) (new : TreapMap Hoon.mugF Blob) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hb : slot? 30 ctx = some (HoonMap.toNoun Blob.toNoun bl)) (hrd : slot? 6 ctx = some (jugN rd)) :
    ∀ (rs : Bool × TreapMap Hoon.mugF Blob) (x_o x_b x_changed x_new : Noun),
      fits store remove_empty_middle_main_context ctx → middleStepL bl rd fuel o b changed new = some rs →
      x_o = (A o) → x_b = b.toNoun → x_changed = (flag changed) → x_new = (HoonMap.toNoun Blob.toNoun new) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C (C x_o x_b) (C x_changed x_new)) ctx)) formula7
        = some (Tone.zero (C (flag rs.1) (HoonMap.toNoun Blob.toNoun rs.2))) := by
  link_no_info (
  intro rs x_o x_b x_changed x_new hctx he hx_o hx_b hx_changed hx_new gul tr; subst hx_o hx_b hx_changed hx_new; unfold middleStepL at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [remove_empty_middle_main_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^2/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, middleFinL, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, termin_noun_eq, flag, formula18, putBy_link, putByT_link, slotLit])
  link_rounds 160 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^2/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, middleFinL, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, termin_noun_eq, flag, formula18, putBy_link, putByT_link, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/remove-empty-middle/$/^2/rewrite-hop».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Jmp.toNoun_mk, nock_exec, *]; done))) | (link_rw («s5/remove-empty-middle/$/^2/rewrite-jump».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Jmp.toNoun_mk, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | ((simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at *) <;> (repeat link_cases_hyp) <;> (try subst_vars)) | (first | (link_rw (putByBlob_link lib new o b _ (Termin.clq _ _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.eqq _ _ _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.brn _ _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.brz _ _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.hop _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.jmp _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.jmf _ _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.jsp _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.jsf _ _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.don _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.bom _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.dox _ _)) (rfl)) | (link_rw (putByBlob_link lib new o b _ (Termin.lti _ _ _ _)) (rfl))) | (link_peek <;> (try link_norm [middleFinL, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, termin_noun_eq, flag, formula18, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^2/$/^0/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, middleFinL, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, termin_noun_eq, flag, formula18, putBy_link, putByT_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [middleFinL, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, termin_noun_eq, flag, formula18, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [middleFinL, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, termin_noun_eq, flag, formula18, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
