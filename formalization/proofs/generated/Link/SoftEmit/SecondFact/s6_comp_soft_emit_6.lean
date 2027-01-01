import proofs.generated.Link.SoftEmit.SecondFact.Common

/-
Table `SoftEmit`, arm `s6/comp/$/soft-emit/$/^6/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-emit/$/^6/$` knows of the context of its gate. -/
noncomputable abbrev soft_emit_moves_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-emit/$/^6/$».row.k

theorem soft_emit_moves_formula : store.env «s6/comp/$/soft-emit/$/^6/$».row.f = formula39 := bell39_formula

theorem soft_emit_moves_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^6/$».row.k x) :
    minkR lib gul t x formula39 = nommG lib gul t x «s6/comp/$/soft-emit/$/^6/$».nomm := soft_emit_moves_formula ▸ «s6/comp/$/soft-emit/$/^6/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `moves` of `+soft-emit`** (generated), in the call form: on its subject with the variables
`a b` any nouns that are their encodings, where the model `movsOf` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/soft-emit/$/^6».link (lib : Lib) {ctx : Noun} (a : List Nat) (b : List Nat) :
    ∀ (rs : List Pole) (x_a x_b : Noun),
      fits store soft_emit_moves_context ctx → movsOf a b = some rs →
      x_a = (listNoun A a) → x_b = (listNoun A b) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula39 (C (C x_a x_b) ctx)) formula39
        = some (Tone.zero (listNoun Pole.toNoun rs)) := by
  link_no_info (
  fun_induction movsOf a b <;> intro rs x_a x_b hctx he hx_a hx_b gul tr <;> subst hx_a hx_b
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [soft_emit_moves_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-emit/$/^6/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, Pole.toNoun, Tag.mov])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-emit/$/^6/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, Pole.toNoun, Tag.mov] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNoun, Pole.toNoun, Tag.mov]) <;> try link_simp [«s6/comp/$/soft-emit/$/^6/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, Pole.toNoun, Tag.mov]) | link_context | link_split_if | (link_stuck [listNoun, Pole.toNoun, Tag.mov])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Pole.toNoun, Tag.mov]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
