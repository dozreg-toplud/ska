import proofs.generated.Link.WalkKern.SecondFact.Common
import proofs.generated.Link.WalkKern.SecondFact.s7_lazy_way
import proofs.generated.Link.WalkKern.SecondFact.s7_sure

/-
Table `WalkKern`, arm `s7/lazy-ent/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s7/lazy-ent/$` knows of the context of its gate. -/
noncomputable abbrev lazy_ent_context : Knowledge := Knowledge.slotP store [true, true] «s7/lazy-ent/$».row.k

theorem lazy_ent_formula : store.env «s7/lazy-ent/$».row.f = formula13 := bell13_formula

theorem lazy_ent_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/lazy-ent/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s7/lazy-ent/$».nomm := lazy_ent_formula ▸ «s7/lazy-ent/$».runs_nomm lib gul t hx

/-- **The second fact of `+lazy-ent`** (generated): on the gate with the sample `[]`, the Nock of the pill is `lazyEnt`. -/
theorem «s7/lazy-ent».link (lib : Lib) {ctx : Noun} (hctx : fits store lazy_ent_context ctx) (sam : Noun) (hs : sam = C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C sam ctx)) formula13
      = some (Tone.zero (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) := by
  link_no_info (
  (try (
    have h_lazy_way : ∀ (sam : Noun) (hs : sam = A 0) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C sam ctx)) formula6
            = some (Tone.zero (A 0)) :=
        fun sam hs gul tr => «s7/lazy-way».link lib (ctx := ctx) (by prove_fits!) sam hs  gul tr
    skip))
  (try (
    have h_sure : ∀ (sam : Noun) (hs : sam = sureNoun (Sure.bunt : Sure S)) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C sam ctx)) formula12
            = some (Tone.zero (sureNoun (Sure.bunt : Sure S))) :=
        fun sam hs Sure.bunt gul tr => «s7/sure».link lib (ctx := ctx) (by prove_fits!) sam hs Sure.bunt  gul tr
    (try simp only [needNoun, Tag.none, (show needNoun Need.none = C (A 1701736302) (A 0) from rfl)] at h_sure)
    skip))
  subst hs; intros
  all_goals (try link_norm [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)])
  all_goals (try rw [lazy_ent_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s7/lazy-ent/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)])
  link_rounds 40 (any_goals (first | link_simp [«s7/lazy-ent/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row94_runs_nomm lib _ _ (by prove_fits)]) | (rw [row96_runs_nomm lib _ _ (by prove_fits)]) | (rw [row109_runs_nomm lib _ _ (by prove_fits)]) | (rw [row112_runs_nomm lib _ _ (by prove_fits)]) | (rw [row113_runs_nomm lib _ _ (by prove_fits)]) | (rw [row117_runs_nomm lib _ _ (by prove_fits)]) | (rw [row119_runs_nomm lib _ _ (by prove_fits)]) | (rw [row127_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s7/lazy-way».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s7/sure».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)]) <;> try link_simp [«s7/lazy-ent/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)]) | link_context | link_split_if | (link_stuck [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)]))
  all_goals (try grind)
  )

end Gen.WalkKern
end Link
end Formalization
