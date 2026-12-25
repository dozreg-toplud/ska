import proofs.generated.Link.Inter.SecondFact.Common

/-
Table `Inter`, arm `s6/looks/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/looks/$` knows of the context of its gate. -/
noncomputable abbrev looks_context : Knowledge := Knowledge.slotP store [true, true] «s6/looks/$».row.k

theorem looks_formula : store.env «s6/looks/$».row.f = formula3 := bell3_formula

theorem looks_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/looks/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s6/looks/$».nomm := looks_formula ▸ «s6/looks/$».runs_nomm lib gul t hx

/-- **The second fact of `+looks`** (generated): on the gate with the sample `[lok]`, the Nock of the pill is `looks`. -/
theorem «s6/looks».link (lib : Lib) {ctx : Noun} (hctx : fits store looks_context ctx) (lok : S) (hl2 : slot? 65535 ctx = some Pill.layer2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (HoonSet.toNoun lok) ctx)) formula3
      = some (Tone.zero (listNoun A (looks lok))) := by
  link_no_info (
  skip; intros
  all_goals (try link_norm [listNoun, formula49, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula50, sortGth_link, slotLit])
  all_goals (try rw [looks_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/looks/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, listNoun, formula49, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula50, sortGth_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/looks/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, listNoun, formula49, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula50, sortGth_link, slotLit] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [listNoun, formula49, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula50, sortGth_link, slotLit]) <;> try link_simp [«s6/looks/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, listNoun, formula49, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula50, sortGth_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, formula49, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula50, sortGth_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, formula49, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula50, sortGth_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
