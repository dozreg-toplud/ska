import proofs.generated.Link.SoftEmit.SecondFact.Common

/-
Table `SoftEmit`, arm `s6/rets-size/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftEmit
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/rets-size/$` knows of the context of its gate. -/
noncomputable abbrev rets_size_context : Knowledge := Knowledge.slotP store [true, true] «s6/rets-size/$».row.k

theorem rets_size_formula : store.env «s6/rets-size/$».row.f = formula28 := bell28_formula

theorem rets_size_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-size/$».row.k x) :
    minkR lib gul t x formula28 = nommG lib gul t x «s6/rets-size/$».nomm := rets_size_formula ▸ «s6/rets-size/$».runs_nomm lib gul t hx

/-- **The second fact of `+rets-size`** (generated): on the gate with the sample `[r_]`, the Nock of the pill is `Rets.size`. -/
theorem «s6/rets-size».link (lib : Lib) {ctx : Noun} (hctx : fits store rets_size_context ctx) (r_ : Rets) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula28 (C r_.toNoun ctx)) formula28
      = some (Tone.zero (A (Rets.size r_))) := by
  link_no_info (
  fun_induction Rets.size r_ <;> intros
  all_goals (try link_norm [Rets.toNoun, Tag.formC, formula68, add_link, slotLit])
  all_goals (try rw [rets_size_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-size/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, Rets.toNoun, Tag.formC, formula68, add_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-size/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, Rets.toNoun, Tag.formC, formula68, add_link, slotLit] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [Rets.toNoun, Tag.formC, formula68, add_link, slotLit]) <;> try link_simp [«s6/rets-size/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, Rets.toNoun, Tag.formC, formula68, add_link, slotLit]) | link_context | link_split_if | (link_stuck [Rets.toNoun, Tag.formC, formula68, add_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Rets.toNoun, Tag.formC, formula68, add_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
