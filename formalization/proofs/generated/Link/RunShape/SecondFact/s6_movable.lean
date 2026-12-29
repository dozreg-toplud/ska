import proofs.generated.Link.RunShape.SecondFact.Common

/-
Table `RunShape`, arm `s6/movable/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RunShape
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/movable/$` knows of the context of its gate. -/
noncomputable abbrev movable_context : Knowledge := Knowledge.slotP store [true, true] «s6/movable/$».row.k

theorem movable_formula : store.env «s6/movable/$».row.f = formula21 := bell21_formula

theorem movable_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/movable/$».row.k x) :
    minkR lib gul t x formula21 = nommG lib gul t x «s6/movable/$».nomm := movable_formula ▸ «s6/movable/$».runs_nomm lib gul t hx

/-- **The second fact of `+movable`** (generated): on the gate with the sample `[l t]`, the Nock of the pill is `movable`. -/
theorem «s6/movable».link (lib : Lib) {ctx : Noun} (hctx : fits store movable_context ctx) (l : NeedOrd) (t : NeedOrd) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C (C l.toNoun t.toNoun) ctx)) formula21
      = some (Tone.zero (flag (movable l t))) := by
  link_no_info (
  fun_induction movable l t <;> intros
  all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax])
  all_goals (try rw [movable_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/movable/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax])
  link_rounds 40 (any_goals (first | link_simp [«s6/movable/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax] | (rw [row69_runs_nomm lib _ _ (by prove_fits)]) | (rw [row71_runs_nomm lib _ _ (by prove_fits)]) | (rw [row72_runs_nomm lib _ _ (by prove_fits)]) | (rw [row73_runs_nomm lib _ _ (by prove_fits)]) | (rw [row75_runs_nomm lib _ _ (by prove_fits)]) | (rw [row76_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row79_runs_nomm lib _ _ (by prove_fits)]) | (rw [row80_runs_nomm lib _ _ (by prove_fits)]) | (rw [row81_runs_nomm lib _ _ (by prove_fits)]) | (rw [row82_runs_nomm lib _ _ (by prove_fits)]) | (rw [row83_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row85_runs_nomm lib _ _ (by prove_fits)]) | (rw [row133_runs_nomm lib _ _ (by prove_fits)]) | (rw [row134_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]) <;> try link_simp [«s6/movable/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]))
  all_goals (try grind)
  )

end Gen.RunShape
end Link
end Formalization
