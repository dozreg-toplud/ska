import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_full_ord

/-
Table `Inter`, arm `s6/held-out/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inter
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/held-out/$` knows of the context of its gate. -/
noncomputable abbrev held_out_context : Knowledge := Knowledge.slotP store [true, true] «s6/held-out/$».row.k

theorem held_out_formula : store.env «s6/held-out/$».row.f = formula30 := bell30_formula

theorem held_out_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/held-out/$».row.k x) :
    minkR lib gul t x formula30 = nommG lib gul t x «s6/held-out/$».nomm := held_out_formula ▸ «s6/held-out/$».runs_nomm lib gul t hx

/-- **The second fact of `+held-out`** (generated): on the gate with the sample `[ned fre]`, the Nock of the pill is `heldOut`. -/
theorem «s6/held-out».link (lib : Lib) {ctx : Noun} (hctx : fits store held_out_context ctx) (ned : NeedOrd) (fre : Cape) :
    ∀ r, heldOut ned fre = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula30 (C (C ned.toNoun fre.toNoun) ctx)) formula30 = some (Tone.zero r.toNoun) := by
  link_no_info (
  fun_induction heldOut ned fre <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [held_out_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/held-out/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/held-out/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/full-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun]) <;> try link_simp [«s6/held-out/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun]) | link_context | (link_hyp_split <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
