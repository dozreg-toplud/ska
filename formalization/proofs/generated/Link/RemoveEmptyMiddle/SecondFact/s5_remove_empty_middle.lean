import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_2
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_1

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveEmptyMiddle
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-empty-middle/$` knows of the context of its gate. -/
noncomputable abbrev remove_empty_middle_context : Knowledge := Knowledge.slotP store [true, true] «s5/remove-empty-middle/$».row.k

theorem remove_empty_middle_formula : store.env «s5/remove-empty-middle/$».row.f = formula14 := bell14_formula

theorem remove_empty_middle_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$».row.k x) :
    minkR lib gul t x formula14 = nommG lib gul t x «s5/remove-empty-middle/$».nomm := remove_empty_middle_formula ▸ «s5/remove-empty-middle/$».runs_nomm lib gul t hx

/-- **The second fact of `+remove-empty-middle`** (generated): on the gate with the sample `[blocks]`, the Nock of the pill is `removeEmptyMiddleL`. -/
theorem «s5/remove-empty-middle».link (lib : Lib) {ctx : Noun} (hctx : fits store remove_empty_middle_context ctx) (fuel : Nat) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, removeEmptyMiddleL fuel blocks = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (HoonMap.toNoun Blob.toNoun blocks) ctx)) formula14 = some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))) := by
  link_no_info (
  intro r he gul tr; rcases removeEmptyMiddleL_cases he with ⟨ha, hm⟩ | ⟨ha, hm⟩ <;> clear he; intros
  all_goals (try rw [remove_empty_middle_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, flag, jugN_empty, formula31, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, flag, jugN_empty, formula31, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/remove-empty-middle/$/^2».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rw (anyEmptyHop_link lib blocks) (first | rfl | (intro b gul tr; exact emptyHopF_link lib b _ gul tr))) | (link_rw (repReaders_link lib blocks) (first | (intro o b acc gul tr; exact «s5/remove-empty-middle/$/^1».link lib o b acc hl2 _ _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) rfl rfl rfl gul tr))) | (link_rw («s5/remove-empty-middle/$/^2».link lib blocks (rdFoldH blocks (HoonMapKeys.keys blocks) Ana.Treap.empty) fuel) (first | exact hm | prove_fits! | (simp [nock_exec, *]; done))) | (link_rw («s5/remove-empty-middle/$/^2».link lib blocks Ana.Treap.empty fuel) (first | exact hm | prove_fits! | (simp [nock_exec, jugN_empty, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, flag, jugN_empty, formula31, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, flag, jugN_empty, formula31, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, flag, jugN_empty, formula31, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, flag, jugN_empty, formula31, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [flag, jugN_empty, formula31, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
