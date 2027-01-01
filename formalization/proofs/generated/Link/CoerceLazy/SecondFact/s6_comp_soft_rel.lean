import proofs.generated.Link.CoerceLazy.SecondFact.Common
import proofs.generated.Link.CoerceLazy.SecondFact.s6_gep

/-
Table `CoerceLazy`, arm `s6/comp/$/soft-rel/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceLazy
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/soft-rel/$` knows of the context of its gate. -/
noncomputable abbrev soft_rel_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-rel/$».row.k

theorem soft_rel_formula : store.env «s6/comp/$/soft-rel/$».row.f = formula21 := bell21_formula

theorem soft_rel_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-rel/$».row.k x) :
    minkR lib gul t x formula21 = nommG lib gul t x «s6/comp/$/soft-rel/$».nomm := soft_rel_formula ▸ «s6/comp/$/soft-rel/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-rel`** (generated): on the gate with the sample `[node pre x]`, the Nock of the pill is `softRel`. -/
theorem «s6/comp/$/soft-rel».link (lib : Lib) {ctx : Noun} (hctx : fits store soft_rel_context ctx) (node : Nat) (pre : Nat) (x : Nat) (hl1 : slot? 2097151 ctx = some Pill.layer1) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ r, softRel node pre x = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C (C (C (A node) (A pre)) (A x)) ctx)) formula21 = some (Tone.zero (C (A r.1) (A r.2))) := by
  link_no_info (
  unfold softRel; intro r he gul tr
  all_goals (try rw [soft_rel_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-rel/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, unitNoun_link_none, unitNoun_link_some, formula70, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-rel/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, unitNoun_link_none, unitNoun_link_some, formula70, slotLit] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row56_runs_nomm lib _ _ (by prove_fits)]) | (rw [row57_runs_nomm lib _ _ (by prove_fits)]) | (rw [row58_runs_nomm lib _ _ (by prove_fits)]) | (rw [row59_runs_nomm lib _ _ (by prove_fits)]) | (rw [row60_runs_nomm lib _ _ (by prove_fits)]) | (rw [row61_runs_nomm lib _ _ (by prove_fits)]) | (rw [row62_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row90_runs_nomm lib _ _ (by prove_fits)]) | (rw [row99_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (peg_link lib) (first | omega | assumption | (simp [nock_exec, *]; done) | (first | omega | (exact gep_pos (by assumption))))) | (link_rw («s6/gep».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done) | (first | omega | assumption | (apply metF_mono; omega) | (exact Nat.two_pow_pos _) | (simp [nock_exec, *]; done)) | (first | omega | (exact gep_pos (by assumption))))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, unitNoun_link_none, unitNoun_link_some, formula70, slotLit]) <;> try link_simp [«s6/comp/$/soft-rel/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, unitNoun_link_none, unitNoun_link_some, formula70, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, unitNoun_link_none, unitNoun_link_some, formula70, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, unitNoun_link_none, unitNoun_link_some, formula70, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, formula70, slotLit]))
  all_goals (try grind)
  )

end Gen.CoerceLazy
end Link
end Formalization
