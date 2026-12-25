import proofs.generated.Link.Alias.SecondFact.Common
import proofs.generated.Link.Alias.SecondFact.s5_alias_0_join_info_0

/-
Table `Alias`, arm `s5/alias/$/^0/join-info/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Alias
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/alias/$/^0/join-info/$` knows of the context of its gate. -/
noncomputable abbrev join_info_context : Knowledge := Knowledge.slotP store [true, true] «s5/alias/$/^0/join-info/$».row.k

theorem join_info_formula : store.env «s5/alias/$/^0/join-info/$».row.f = formula7 := bell7_formula

theorem join_info_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/join-info/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s5/alias/$/^0/join-info/$».nomm := join_info_formula ▸ «s5/alias/$/^0/join-info/$».runs_nomm lib gul t hx

/-- **The second fact of `+join-info`** (generated): on the gate with the sample `[a b]`, the Nock of the pill is `joinInfoT`. -/
theorem «s5/alias/$/^0/join-info».link (lib : Lib) {ctx : Noun} (hctx : fits store join_info_context ctx) (a : TreapMap Hoon.mugF (InfoRegT FinMap)) (b : TreapMap Hoon.mugF (InfoRegT FinMap)) (hl2 : slot? 2097151 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C (HoonMap.toNoun InfoRegT.toNoun a) (HoonMap.toNoun InfoRegT.toNoun b)) ctx)) formula7
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (joinInfoT joinRegT a b))) := by
  link_no_info (
  rw [joinInfoT_noun, infoMap_noun a, infoMap_noun b]; intros
  all_goals (try link_norm [slotLit])
  all_goals (try rw [join_info_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/join-info/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/join-info/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, slotLit] | (rw [row27_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/alias/$/^0/join-info/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [infoTreeNoun_nil, infoTreeNoun_node, infoTreeNoun_eq, InfoRegT.toNoun_eq, morT_eq, gorT_eq, nock_exec, *]; done))) | (exact «s5/alias/$/^0/join-info/$/^0».link lib _ _ _ hl2 _ _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) (joinInfoP_run a b) rfl rfl _ _) | (link_peek <;> (try link_norm [slotLit]) <;> try link_simp [«s5/alias/$/^0/join-info/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, slotLit]) | link_context | link_split_if | (link_stuck [slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
