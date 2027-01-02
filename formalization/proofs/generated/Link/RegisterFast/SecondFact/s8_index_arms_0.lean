import proofs.generated.Link.RegisterFast.SecondFact.Common

/-
Table `RegisterFast`, arm `s8/index-arms/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/index-arms/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev index_arms_trap_context : Knowledge := Knowledge.slotP store [true, true, true] «s8/index-arms/$/^0/$».row.k

theorem index_arms_trap_formula : store.env «s8/index-arms/$/^0/$».row.f = formula0 := bell0_formula

theorem index_arms_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/index-arms/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s8/index-arms/$/^0/$».nomm := index_arms_trap_formula ▸ «s8/index-arms/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+index-arms`** (generated), in the call form: on its subject with the variables
`batt pax arms` any nouns that are their encodings, where the model `indexLoopT` returns, the Nock of the pill returns its value. -/
theorem «s8/index-arms/$/^0».link (lib : Lib) {ctx : Noun} (batt : Noun) (pax : Total.Pax) (arms : FinMap Noun (FinMap Total.Pax Unit)) (hl2 : slot? 8191 ctx = some Pill.layer2) :
    ∀ (rs : FinMap Noun (FinMap Total.Pax Unit)) (x_batt x_pax x_arms : Noun),
      fits store index_arms_trap_context ctx → indexLoopT pax batt arms = some rs →
      x_batt = batt → x_pax = pax.toNoun → x_arms = arms.jugNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C formula1 (C (C x_batt (C x_pax x_arms)) ctx))) formula0
        = some (Tone.zero rs.jugNoun) := by
  link_no_info (
  fun_induction indexLoopT pax batt arms <;> intro rs x_batt x_pax x_arms hctx he hx_batt hx_pax hx_arms gul tr <;> subst hx_batt hx_pax hx_arms
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [index_arms_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/index-arms/$/^0/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Total.Pax.toNoun_mk, listNoun, formula5, putArms_link, formula15, putJuT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/index-arms/$/^0/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Total.Pax.toNoun_mk, listNoun, formula5, putArms_link, formula15, putJuT_link, slotLit] | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Total.Pax.toNoun_mk, listNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Total.Pax.toNoun_mk, listNoun, formula5, putArms_link, formula15, putJuT_link, slotLit]) <;> try link_simp [«s8/index-arms/$/^0/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Total.Pax.toNoun_mk, listNoun, formula5, putArms_link, formula15, putJuT_link, slotLit]) | link_context | link_split_if | (link_stuck [Total.Pax.toNoun_mk, listNoun, formula5, putArms_link, formula15, putJuT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Total.Pax.toNoun_mk, listNoun, formula5, putArms_link, formula15, putJuT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
