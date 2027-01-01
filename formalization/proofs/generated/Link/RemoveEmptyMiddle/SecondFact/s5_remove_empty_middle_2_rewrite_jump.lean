import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^2/rewrite-jump/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/remove-empty-middle/$/^2/rewrite-jump/$` knows of the context of its gate. -/
noncomputable abbrev rewrite_jump_context : Knowledge := Knowledge.slotP store [true, true] «s5/remove-empty-middle/$/^2/rewrite-jump/$».row.k

theorem rewrite_jump_formula : store.env «s5/remove-empty-middle/$/^2/rewrite-jump/$».row.f = formula6 := bell6_formula

theorem rewrite_jump_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-jump/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm := rewrite_jump_formula ▸ «s5/remove-empty-middle/$/^2/rewrite-jump/$».runs_nomm lib gul t hx

/-- **The second fact of `+rewrite-jump`** (generated): on the gate with the sample `[j]`, the Nock of the pill is `Opt.rewriteJump`. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-jump».link (lib : Lib) {ctx : Noun} (hctx : fits store rewrite_jump_context ctx) (bl : TreapMap Hoon.mugF Blob) (k : Nat) (j : Jmp) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hb : slot? 30 ctx = some (HoonMap.toNoun Blob.toNoun bl)) :
    ∀ r, Opt.rewriteJump bl k j = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C j.toNoun ctx)) formula6 = some (Tone.zero r.toNoun) := by
  link_no_info (
  fun_induction Opt.rewriteJump bl k j <;> (try rename_i ih) <;> intro r he gul tr <;> (try (simp only [Option.bind_eq_some_iff] at he; obtain ⟨⟨par, body, fin⟩, hn, he⟩ := he; cases fin <;> (try dsimp only at he) <;> (repeat' split at he) <;> (try (have hih := ih _ _ he gul tr)))); intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [rewrite_jump_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula20, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula20, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula20, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula20, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula20, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula20, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula20, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
