import proofs.generated.Link.WalkKern.SecondFact.Common

/-
Table `WalkKern`, arm `s15/set/$/^0/$#5`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WalkKern
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s15/set/$/^0/$#5` knows of the context of its gate. -/
noncomputable abbrev set_g0_5_context : Knowledge := Knowledge.slotP store [true, true] «s15/set/$/^0/$#5».row.k

theorem set_g0_5_formula : store.env «s15/set/$/^0/$#5».row.f = formula11 := bell11_formula

theorem set_g0_5_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/set/$/^0/$#5».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «s15/set/$/^0/$#5».nomm := set_g0_5_formula ▸ «s15/set/$/^0/$#5».runs_nomm lib gul t hx

/-- **The second fact of `+set-g0`** (generated): on the gate with the sample `[]`, the Nock of the pill is `setG0`. -/
theorem «s15/set/$/^0#5».link (lib : Lib) {ctx : Noun} (hctx : fits store set_g0_5_context ctx) (sam : Noun) (hs : sam = A 0) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula11 (C sam ctx)) formula11
      = some (Tone.zero (A 0)) := by
  link_no_info (
  subst hs; intros
  all_goals (try link_norm [])
  all_goals (try rw [set_g0_5_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s15/set/$/^0/$#5».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested])
  link_rounds 40 (any_goals (first | link_simp [«s15/set/$/^0/$#5».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row94_runs_nomm lib _ _ (by prove_fits)]) | (rw [row96_runs_nomm lib _ _ (by prove_fits)]) | (rw [row109_runs_nomm lib _ _ (by prove_fits)]) | (rw [row112_runs_nomm lib _ _ (by prove_fits)]) | (rw [row113_runs_nomm lib _ _ (by prove_fits)]) | (rw [row117_runs_nomm lib _ _ (by prove_fits)]) | (rw [row119_runs_nomm lib _ _ (by prove_fits)]) | (rw [row127_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm []) <;> try link_simp [«s15/set/$/^0/$#5».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested]) | link_context | link_split_if | (link_stuck [])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all []))
  all_goals (try grind)
  )

set_option linter.defProp false in
/-- `«s15/set/$/^0#5».link` at the name of the first row with its formula (`formula7`): what a caller's goal holds. -/
noncomputable def «s15/set/$/^0#5».link_canonical := formula11_canon ▸ @«s15/set/$/^0#5».link

end Gen.WalkKern
end Link
end Formalization
