import proofs.generated.Link.WalkKern.SecondFact.Common
import proofs.generated.Link.WalkKern.SecondFact.s6_gep

/-
Table `WalkKern`, arm `s6/comp/$/soft-rel/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-rel/$` knows of the context of its gate. -/
noncomputable abbrev soft_rel_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-rel/$».row.k

theorem soft_rel_formula : store.env «s6/comp/$/soft-rel/$».row.f = formula2 := bell2_formula

theorem soft_rel_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-rel/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s6/comp/$/soft-rel/$».nomm := soft_rel_formula ▸ «s6/comp/$/soft-rel/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-rel`** (generated): on the gate with the sample `[node pre x]`, the Nock of the pill is `softRel`. -/
theorem «s6/comp/$/soft-rel».link (lib : Lib) {ctx : Noun} (hctx : fits store soft_rel_context ctx) (node : Nat) (pre : Nat) (x : Nat) (hl1 : slot? 2097151 ctx = some Pill.layer1) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ r, softRel node pre x = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C (C (A node) (A pre)) (A x)) ctx)) formula2 = some (Tone.zero (C (A r.1) (A r.2))) := by
  link_no_info (
  unfold softRel; intro r he gul tr
  all_goals (try rw [soft_rel_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-rel/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row126/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula33_fold, formula51_fold, formula53_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, unitNoun_link_none, unitNoun_link_some, formula79, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-rel/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row126/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula33_fold, formula51_fold, formula53_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, unitNoun_link_none, unitNoun_link_some, formula79, slotLit] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row94_runs_nomm lib _ _ (by prove_fits)]) | (rw [row96_runs_nomm lib _ _ (by prove_fits)]) | (rw [row109_runs_nomm lib _ _ (by prove_fits)]) | (rw [row112_runs_nomm lib _ _ (by prove_fits)]) | (rw [row113_runs_nomm lib _ _ (by prove_fits)]) | (rw [row117_runs_nomm lib _ _ (by prove_fits)]) | (rw [row119_runs_nomm lib _ _ (by prove_fits)]) | (rw [row126_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (peg_link lib) (first | omega | assumption | (simp [nock_exec, *]; done) | (first | omega | (exact gep_pos (by assumption))))) | (link_rw («s6/gep».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done) | (first | omega | assumption | (apply metF_mono; omega) | (exact Nat.two_pow_pos _) | (simp [nock_exec, *]; done)) | (first | omega | (exact gep_pos (by assumption))))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, unitNoun_link_none, unitNoun_link_some, formula79, slotLit]) <;> try link_simp [«s6/comp/$/soft-rel/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row126/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula33_fold, formula51_fold, formula53_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, unitNoun_link_none, unitNoun_link_some, formula79, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, unitNoun_link_none, unitNoun_link_some, formula79, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, unitNoun_link_none, unitNoun_link_some, formula79, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, formula79, slotLit]))
  all_goals (try grind)
  )

end Gen.WalkKern
end Link
end Formalization
