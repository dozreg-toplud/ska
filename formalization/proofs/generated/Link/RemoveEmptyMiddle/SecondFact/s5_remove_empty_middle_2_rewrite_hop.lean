import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_2_rewrite_hop_0
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_2_rewrite_hop_1
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_2_rewrite_hop_2

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^2/rewrite-hop/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/remove-empty-middle/$/^2/rewrite-hop/$` knows of the context of its gate. -/
noncomputable abbrev rewrite_hop_context : Knowledge := Knowledge.slotP store [true, true] «s5/remove-empty-middle/$/^2/rewrite-hop/$».row.k

theorem rewrite_hop_formula : store.env «s5/remove-empty-middle/$/^2/rewrite-hop/$».row.f = formula5 := bell5_formula

theorem rewrite_hop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-hop/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm := rewrite_hop_formula ▸ «s5/remove-empty-middle/$/^2/rewrite-hop/$».runs_nomm lib gul t hx

/-- **The second fact of `+rewrite-hop`** (generated): on the gate with the sample `[j]`, the Nock of the pill is `rewriteHopL`. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-hop».link (lib : Lib) {ctx : Noun} (hctx : fits store rewrite_hop_context ctx) (bl : TreapMap Hoon.mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) (k : Nat) (j : Jmp) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hb : slot? 30 ctx = some (HoonMap.toNoun Blob.toNoun bl)) (hrd : slot? 6 ctx = some (jugN rd)) :
    ∀ r, rewriteHopL bl rd k j = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C j.toNoun ctx)) formula5 = some (Tone.zero r.toNoun) := by
  link_no_info (
  induction k generalizing j <;> intro r he gul tr <;> unfold rewriteHopL at he <;> (first | contradiction | rename_i n ih); intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [rewrite_hop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, HoonMap.toNoun_empty, listNoun_pass, formula20, formula21, formula22, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, HoonMap.toNoun_empty, listNoun_pass, formula20, formula21, formula22, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (levy_link lib) (first | first | rfl | assumption | intro x _ gul tr; first | exact h_gate x _ _ gul tr | exact h_gate x _ gul tr | assumption | (simp [nock_exec, *]; done))) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/remove-empty-middle/$/^2/rewrite-hop/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, nock_exec, *]; done))) | (link_rw (levy_link lib A (fun p => rdTestT rd p _)) (first | rfl | assumption | (intro x _ gul tr; exact «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0».link lib rd x _ _ hl2 hrd _ _ _ (by prove_fits_door) rfl rfl rfl gul tr) | (simp [listNoun]; done))) | (link_rw (turn_link lib (unitNoun A) (fun a => unitNoun A (passArgT _ a))) (first | assumption | (intro x _; exact nock_of_minkR («s5/remove-empty-middle/$/^2/rewrite-hop/$/^2».link lib _ x hl2 _ _ (by prove_fits_door) rfl rfl (A 0) [])) | rfl | (simp [listNoun]; done))) | (first | (exact ih ⟨_, _⟩ _ (by assumption) gul tr) | (exact ih _ _ (by assumption) gul tr)) | ((simp only [ite_eq_left (by assumption : ∀ x : Nat, x ∈ (_ : List Nat) → rdTestT _ x _ = true), ite_eq_left (by assumption : Blob.body _ = []), Option.bind_eq_some_iff] at *) <;> (repeat link_cases_hyp)) | (link_peek <;> (try link_norm [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, HoonMap.toNoun_empty, listNoun_pass, formula20, formula21, formula22, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, HoonMap.toNoun_empty, listNoun_pass, formula20, formula21, formula22, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, HoonMap.toNoun_empty, listNoun_pass, formula20, formula21, formula22, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, HoonMap.toNoun_empty, listNoun_pass, formula20, formula21, formula22, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, HoonMap.toNoun_empty, listNoun_pass, formula20, formula21, formula22, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
