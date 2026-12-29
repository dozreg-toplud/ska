import proofs.generated.Link.RunShape.SecondFact.Common
import proofs.generated.Link.RunShape.SecondFact.s6_gep

/-
Table `RunShape`, arm `s6/comp/$/laze-into-sure/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/laze-into-sure/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev laze_into_sure_look_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/comp/$/laze-into-sure/$/^0/$».row.k

theorem laze_into_sure_look_formula : store.env «s6/comp/$/laze-into-sure/$/^0/$».row.f = formula43 := bell43_formula

theorem laze_into_sure_look_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into-sure/$/^0/$».row.k x) :
    minkR lib gul t x formula43 = nommG lib gul t x «s6/comp/$/laze-into-sure/$/^0/$».nomm := laze_into_sure_look_formula ▸ «s6/comp/$/laze-into-sure/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `look` of `+laze-into-sure`** (generated), in the call form: on its subject with the variables
`axe_lok lok_don lok_rec axe` any nouns that are their encodings, where the model `intoLokStep` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/laze-into-sure/$/^0».link (lib : Lib) {ctx sur : Noun} (axe_lok : Nat) (lok_don : S) (lok_rec : S) (axe : Nat) (hl2 : slot? 1048575 ctx = some Pill.layer2) (hl1 : slot? 2097151 ctx = some Pill.layer1) :
    ∀ (rs : S × S) (x_axe_lok x_lok_don x_lok_rec x_axe : Noun),
      fits store laze_into_sure_look_context ctx → intoLokStep axe axe_lok (lok_don, lok_rec) = some rs →
      x_axe_lok = (A axe_lok) → x_lok_don = (HoonSet.toNoun lok_don) → x_lok_rec = (HoonSet.toNoun lok_rec) → x_axe = (A axe) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula43 (C (C x_axe_lok (C x_lok_don x_lok_rec)) (C formula46 (C (C x_axe sur) ctx)))) formula43
        = some (Tone.zero (C (HoonSet.toNoun rs.1) (HoonSet.toNoun rs.2))) := by
  link_no_info (
  intro rs x_axe_lok x_lok_don x_lok_rec x_axe hctx he hx_axe_lok hx_lok_don hx_lok_rec hx_axe gul tr; subst hx_axe_lok hx_lok_don hx_lok_rec hx_axe; unfold intoLokStep at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [laze_into_sure_look_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/laze-into-sure/$/^0/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, formula74, putIn_link, putInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/laze-into-sure/$/^0/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, formula74, putIn_link, putInT_link, slotLit] | (rw [row69_runs_nomm lib _ _ (by prove_fits)]) | (rw [row71_runs_nomm lib _ _ (by prove_fits)]) | (rw [row72_runs_nomm lib _ _ (by prove_fits)]) | (rw [row73_runs_nomm lib _ _ (by prove_fits)]) | (rw [row75_runs_nomm lib _ _ (by prove_fits)]) | (rw [row76_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row79_runs_nomm lib _ _ (by prove_fits)]) | (rw [row80_runs_nomm lib _ _ (by prove_fits)]) | (rw [row81_runs_nomm lib _ _ (by prove_fits)]) | (rw [row82_runs_nomm lib _ _ (by prove_fits)]) | (rw [row83_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row85_runs_nomm lib _ _ (by prove_fits)]) | (rw [row133_runs_nomm lib _ _ (by prove_fits)]) | (rw [row134_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/gep».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done) | (first | omega | assumption | (apply metF_mono; omega) | (exact Nat.two_pow_pos _) | (simp [nock_exec, *]; done)))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [formula74, putIn_link, putInT_link, slotLit]) <;> try link_simp [«s6/comp/$/laze-into-sure/$/^0/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, formula74, putIn_link, putInT_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [formula74, putIn_link, putInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [formula74, putIn_link, putInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RunShape
end Link
end Formalization
