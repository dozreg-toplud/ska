import proofs.generated.Link.TrimWorker.SecondFact.Common

/-
Table `TrimWorker`, arm `s5/kept-by/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.TrimWorker
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/kept-by/$` knows of the context of its gate. -/
noncomputable abbrev kept_by_context : Knowledge := Knowledge.slotP store [true, true] «s5/kept-by/$».row.k

theorem kept_by_formula : store.env «s5/kept-by/$».row.f = formula2 := bell2_formula

theorem kept_by_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/kept-by/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s5/kept-by/$».nomm := kept_by_formula ▸ «s5/kept-by/$».runs_nomm lib gul t hx

/-- **The second fact of `+kept-by`** (generated): on the gate with the sample `[xs rs used]`, the Nock of the pill is `Worker.keptBy`. -/
theorem «s5/kept-by».link (lib : Lib) {ctx : Noun} (hctx : fits store kept_by_context ctx) (xs : List (Option Nat)) (rs : List Nat) (used : FinMap Nat Unit) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, Worker.keptBy (fun i => decide (i ∈ HoonSet.toList used)) xs rs = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C (listNoun (unitNoun A) xs) (C (listNoun A rs) (Ana.Treap.setNoun used))) ctx)) formula2 = some (Tone.zero (listNoun (unitNoun A) r)) := by
  link_no_info (
  fun_induction Worker.keptBy (fun i => decide (i ∈ HoonSet.toList used)) xs rs <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [kept_by_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/kept-by/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, flag, formula12, hasIn_link, hasInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/kept-by/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, flag, formula12, hasIn_link, hasInT_link, slotLit] | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, flag, formula12, hasIn_link, hasInT_link, slotLit]) <;> try link_simp [«s5/kept-by/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, flag, formula12, hasIn_link, hasInT_link, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, flag, formula12, hasIn_link, hasInT_link, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, flag, formula12, hasIn_link, hasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, flag, formula12, hasIn_link, hasInT_link, slotLit]))
  all_goals (try grind)

  rename_i x xs p ps gul tr rest h ih
  erw [hasIn_link lib used p gul tr]
  by_cases hp : p ∈ HoonSet.toList used <;> simp [flag, hp] <;> rfl
  )

end Gen.TrimWorker
end Link
end Formalization
