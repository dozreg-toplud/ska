import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_free_0

/-
Table `SoftEmit`, arm `s6/comp/$/soft-free/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-free/$` knows of the context of its gate. -/
noncomputable abbrev soft_free_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-free/$».row.k

theorem soft_free_formula : store.env «s6/comp/$/soft-free/$».row.f = formula27 := bell27_formula

theorem soft_free_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$».row.k x) :
    minkR lib gul t x formula27 = nommG lib gul t x «s6/comp/$/soft-free/$».nomm := soft_free_formula ▸ «s6/comp/$/soft-free/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-free`** (generated): on the gate with the sample `[o las dfs]`, the Nock of the pill is `softFreeT`. -/
theorem «s6/comp/$/soft-free».link (lib : Lib) {ctx : Noun} (hctx : fits store soft_free_context ctx) (blocks : TreapMap Hoon.mugF Blob) (n : Nat) (o las : Nat) (dfs : FinMap Nat Unit) (hbl : slot? 222 ctx = some (HoonMap.toNoun Blob.toNoun blocks)) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ r, softFreeT (S := S) blocks las dfs n [o] HoonSet.empty = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula27 (C (C (A o) (C (A las) (Ana.Treap.setNoun dfs))) ctx)) formula27 = some (Tone.zero (flag r)) := by
  link_no_info (
  intros
  all_goals (try rw [soft_free_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-free/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, HoonSet.toNoun_empty, listNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-free/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, HoonSet.toNoun_empty, listNoun, slotLit] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/comp/$/soft-free/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, HoonSet.toNoun_empty, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, listNoun, slotLit]) <;> try link_simp [«s6/comp/$/soft-free/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, HoonSet.toNoun_empty, listNoun, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, listNoun, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, listNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonSet.toNoun_empty, listNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
