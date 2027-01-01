import proofs.generated.Link.Inter.SecondFact.Common

/-
Table `Inter`, arm `s6/hed-lore/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/hed-lore/$` knows of the context of its gate. -/
noncomputable abbrev hed_lore_context : Knowledge := Knowledge.slotP store [true, true] «s6/hed-lore/$».row.k

theorem hed_lore_formula : store.env «s6/hed-lore/$».row.f = formula15 := bell15_formula

theorem hed_lore_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hed-lore/$».row.k x) :
    minkR lib gul t x formula15 = nommG lib gul t x «s6/hed-lore/$».nomm := hed_lore_formula ▸ «s6/hed-lore/$».runs_nomm lib gul t hx

/-- **The second fact of `+hed-lore`** (generated): on the gate with the sample `[l]`, the Nock of the pill is `Lore.hed`. -/
theorem «s6/hed-lore».link (lib : Lib) {ctx : Noun} (hctx : fits store hed_lore_context ctx) (l : Lore) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula15 (C l.toNoun ctx)) formula15
      = some (Tone.zero (Lore.hed l).toNoun) := by
  link_no_info (
  unfold Lore.hed; intros
  all_goals (try link_norm [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit])
  all_goals (try rw [hed_lore_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/hed-lore/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/hed-lore/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit]) <;> try link_simp [«s6/hed-lore/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit]) | link_context | link_split_if | (link_stuck [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
