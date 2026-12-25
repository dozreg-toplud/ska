import proofs.generated.Link.RegisterFast.SecondFact.Common
import proofs.generated.Link.RegisterFast.SecondFact.s8_index_arms_0

/-
Table `RegisterFast`, arm `s8/index-arms/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RegisterFast
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/index-arms/$` knows of the context of its gate. -/
noncomputable abbrev index_arms_context : Knowledge := Knowledge.slotP store [true, true] «s8/index-arms/$».row.k

theorem index_arms_formula : store.env «s8/index-arms/$».row.f = formula1 := bell1_formula

theorem index_arms_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/index-arms/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s8/index-arms/$».nomm := index_arms_formula ▸ «s8/index-arms/$».runs_nomm lib gul t hx

/-- **The second fact of `+index-arms`** (generated): on the gate with the sample `[batt pax arms]`, the Nock of the pill is `Total.indexArms`. -/
theorem «s8/index-arms».link (lib : Lib) {ctx : Noun} (hctx : fits store index_arms_context ctx) (batt : Noun) (pax : Noun) (arms : Noun) (hl2 : slot? 8191 ctx = some Pill.layer2) :
    ∀ r, Total.indexArms batt pax arms = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C batt (C pax arms)) ctx)) formula1 = some (Tone.zero r) := by
  link_no_info (
  have hloop := fun (r : Noun) (e : Total.indexLoop pax batt arms = some r) (gul : Noun) (tr : Trace) => «s8/index-arms/$/^0».link lib (ctx := ctx) batt pax arms hl2 r batt pax arms (by prove_fits) ((indexLoop_eq pax batt arms).symm.trans e) rfl rfl rfl gul tr
  unfold Total.indexArms; intro r he gul tr; rcases hh : Hoon.juHasF Hoon.mugF batt pax arms with _ | _ | _ <;> (try simp only [hh, Option.bind_some, Option.bind_none, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Option.some.injEq] at he) <;> (try have hl := hloop _ he); intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [index_arms_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/index-arms/$».nomm, «row9/».nomm, «row12/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula9_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, formula4, juHas_link_s, formula15, hasJuT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/index-arms/$».nomm, «row9/».nomm, «row12/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula9_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, formula4, juHas_link_s, formula15, hasJuT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/index-arms/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [formula4, juHas_link_s, formula15, hasJuT_link, slotLit]) <;> try link_simp [«s8/index-arms/$».nomm, «row9/».nomm, «row12/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula9_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, formula4, juHas_link_s, formula15, hasJuT_link, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [formula4, juHas_link_s, formula15, hasJuT_link, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [formula4, juHas_link_s, formula15, hasJuT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [formula4, juHas_link_s, formula15, hasJuT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
