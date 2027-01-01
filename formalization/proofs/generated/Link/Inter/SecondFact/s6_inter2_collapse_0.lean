import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_inter2_fix_round

/-
Table `Inter`, arm `s6/inter2-collapse/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/inter2-collapse/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev inter2_collapse_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/inter2-collapse/$/^0/$».row.k

theorem inter2_collapse_trap_formula : store.env «s6/inter2-collapse/$/^0/$».row.f = formula27 := bell27_formula

theorem inter2_collapse_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-collapse/$/^0/$».row.k x) :
    minkR lib gul t x formula27 = nommG lib gul t x «s6/inter2-collapse/$/^0/$».nomm := inter2_collapse_trap_formula ▸ «s6/inter2-collapse/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+inter2-collapse`** (generated), in the call form: on its subject with the variables
`less fix` any nouns that are their encodings, where the model `fixLoop` returns, the Nock of the pill returns its value. -/
theorem «s6/inter2-collapse/$/^0».link (lib : Lib) {ctx intr : Noun} (less : Lore) (k : Nat) (fix : I2) (h_fix_round : ∀ (prev : I2) (less : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula24 (C (C prev.toNoun (C less.les.toNoun less.hel.toNoun)) ctx)) formula24 = some (Tone.zero (fixRound less prev NeedOrd.none).toNoun)) :
    ∀ (rs : I2) (x_less x_fix : Noun),
      fits store inter2_collapse_trap_context ctx → fixLoop less k fix = some rs →
      x_less = less.toNoun → x_fix = fix.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula27 (C x_fix (C formula28 (C (C intr x_less) ctx)))) formula27
        = some (Tone.zero rs.toNoun) := by
  link_no_info (
  fun_induction fixLoop less k fix <;> intro rs x_less x_fix hctx he hx_less hx_fix gul tr <;> subst hx_less hx_fix
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    (try (
      have h_inter2_fix_round : ∀ (prev : I2) (less : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula24 (C (C prev.toNoun less.toNoun) ctx)) formula24
              = some (Tone.zero (fixRound less prev NeedOrd.none).toNoun) :=
          fun prev less gul tr => «s6/inter2-fix-round».link lib (ctx := ctx) (by prove_fits!) prev less (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [fixRoundT] at h_inter2_fix_round)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [inter2_collapse_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inter2-collapse/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/inter2-collapse/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/inter2-fix-round».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Lore.toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Lore.toNoun, Cape.toNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Lore.toNoun, Cape.toNoun]) <;> try link_simp [«s6/inter2-collapse/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun]) | link_context | link_split_if | (link_stuck [Lore.toNoun, Cape.toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Lore.toNoun, Cape.toNoun]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
