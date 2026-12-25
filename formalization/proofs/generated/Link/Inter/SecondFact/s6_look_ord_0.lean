import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_look_ord_0_0

/-
Table `Inter`, arm `s6/look-ord/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/look-ord/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev look_ord_step_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/look-ord/$/^0/$».row.k

theorem look_ord_step_formula : store.env «s6/look-ord/$/^0/$».row.f = formula2 := bell2_formula

theorem look_ord_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s6/look-ord/$/^0/$».nomm := look_ord_step_formula ▸ «s6/look-ord/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+look-ord`** (generated), in the call form: on its subject with the variables
`axe new` any nouns that are their encodings, where the model `SkaModel.Comp.lookStep` returns, the Nock of the pill returns its value. -/
theorem «s6/look-ord/$/^0».link (lib : Lib) {ctx sam : Noun} (axe : Nat) (new : NeedOrd) (hl2 : slot? 65535 ctx = some Pill.layer2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (rs : NeedOrd) (x_axe x_new : Noun),
      fits store look_ord_step_context ctx → SkaModel.Comp.lookStep new axe = some rs →
      x_axe = (A axe) → x_new = new.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C x_axe x_new) (C formula4 (C sam ctx)))) formula2
        = some (Tone.zero rs.toNoun) := by
  link_no_info (
  intro rs x_axe x_new hctx he hx_axe hx_new gul tr; subst hx_axe hx_new; unfold SkaModel.Comp.lookStep at he
  all_goals (
    have h0 : ¬ axe = 0 := by rintro rfl; simp at he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [look_ord_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/look-ord/$/^0/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, lookWalk_eq, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/look-ord/$/^0/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, lookWalk_eq, slotLit] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/look-ord/$/^0/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done) | (first | omega | assumption | (apply hmp; omega)))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, lookWalk_eq, slotLit]) <;> try link_simp [«s6/look-ord/$/^0/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, lookWalk_eq, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, lookWalk_eq, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, lookWalk_eq, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
