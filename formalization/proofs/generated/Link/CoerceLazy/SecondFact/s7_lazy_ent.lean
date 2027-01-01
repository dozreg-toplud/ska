import proofs.generated.Link.CoerceLazy.SecondFact.Common
import proofs.generated.Link.CoerceLazy.SecondFact.s7_lazy_way
import proofs.generated.Link.CoerceLazy.SecondFact.s7_sure

/-
Table `CoerceLazy`, arm `s7/lazy-ent/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s7/lazy-ent/$` knows of the context of its gate. -/
noncomputable abbrev lazy_ent_context : Knowledge := Knowledge.slotP store [true, true] «s7/lazy-ent/$».row.k

theorem lazy_ent_formula : store.env «s7/lazy-ent/$».row.f = formula10 := bell10_formula

theorem lazy_ent_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/lazy-ent/$».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «s7/lazy-ent/$».nomm := lazy_ent_formula ▸ «s7/lazy-ent/$».runs_nomm lib gul t hx

/-- **The second fact of `+lazy-ent`** (generated): on the gate with the sample `[]`, the Nock of the pill is `lazyEnt`. -/
theorem «s7/lazy-ent».link (lib : Lib) {ctx : Noun} (hctx : fits store lazy_ent_context ctx) (sam : Noun) (hs : sam = C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C sam ctx)) formula10
      = some (Tone.zero (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) := by
  link_no_info (
  (try (
    have h_lazy_way : ∀ (sam : Noun) (hs : sam = A 0) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C sam ctx)) formula3
            = some (Tone.zero (A 0)) :=
        fun sam hs gul tr => «s7/lazy-way».link lib (ctx := ctx) (by prove_fits!) sam hs  gul tr
    skip))
  (try (
    have h_sure : ∀ (sam : Noun) (hs : sam = sureNoun (Sure.bunt : Sure S)) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C sam ctx)) formula9
            = some (Tone.zero (sureNoun (Sure.bunt : Sure S))) :=
        fun sam hs Sure.bunt gul tr => «s7/sure».link lib (ctx := ctx) (by prove_fits!) sam hs Sure.bunt  gul tr
    (try simp only [needNoun, Tag.none, (show needNoun Need.none = C (A 1701736302) (A 0) from rfl)] at h_sure)
    skip))
  subst hs; intros
  all_goals (try link_norm [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)])
  all_goals (try rw [lazy_ent_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s7/lazy-ent/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)])
  link_rounds 40 (any_goals (first | link_simp [«s7/lazy-ent/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row56_runs_nomm lib _ _ (by prove_fits)]) | (rw [row57_runs_nomm lib _ _ (by prove_fits)]) | (rw [row58_runs_nomm lib _ _ (by prove_fits)]) | (rw [row59_runs_nomm lib _ _ (by prove_fits)]) | (rw [row60_runs_nomm lib _ _ (by prove_fits)]) | (rw [row61_runs_nomm lib _ _ (by prove_fits)]) | (rw [row62_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row90_runs_nomm lib _ _ (by prove_fits)]) | (rw [row99_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s7/lazy-way».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s7/sure».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)]) <;> try link_simp [«s7/lazy-ent/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)]) | link_context | link_split_if | (link_stuck [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty, (show sureNoun (Sure.bunt : Sure S) = C (C (A 1701736302) (A 0)) (A 0) from by first | rfl | kernel_rfl)]))
  all_goals (try grind)
  )

end Gen.CoerceLazy
end Link
end Formalization
