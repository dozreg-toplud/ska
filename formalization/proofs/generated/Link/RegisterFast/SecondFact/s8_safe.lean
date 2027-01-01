import proofs.generated.Link.RegisterFast.SecondFact.Common

/-
Table `RegisterFast`, arm `s8/safe/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/safe/$` knows of the context of its gate. -/
noncomputable abbrev safe_context : Knowledge := Knowledge.slotP store [true, true] «s8/safe/$».row.k

theorem safe_formula : store.env «s8/safe/$».row.f = formula4 := bell4_formula

theorem safe_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s8/safe/$».nomm := safe_formula ▸ «s8/safe/$».runs_nomm lib gul t hx

/-- **The second fact of `+safe`** (generated): on the gate with the sample `[fol]`, the Nock of the pill is `safeR`. -/
theorem «s8/safe».link (lib : Lib) {ctx : Noun} (hctx : fits store safe_context ctx) (fol : Noun) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C fol ctx)) formula4
      = some (Tone.zero (unitNoun (fun p : Noun × Noun => C p.1 p.2) (safeR fol))) := by
  link_no_info (
  fun_induction safeR fol <;> intros
  all_goals (try link_norm [unitNoun_link_none, unitNoun_link_some, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot])
  all_goals (try rw [safe_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/safe/$».nomm, «row11/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula11_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, unitNoun_link_none, unitNoun_link_some, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot])
  link_rounds 40 (any_goals (first | link_simp [«s8/safe/$».nomm, «row11/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula11_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, unitNoun_link_none, unitNoun_link_some, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot] | (rw [row11_runs_nomm lib _ _ (by prove_fits)]) | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [unitNoun_link_none, unitNoun_link_some, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot]) <;> try link_simp [«s8/safe/$».nomm, «row11/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula11_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, unitNoun_link_none, unitNoun_link_some, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot]) | link_context | link_split_if | (link_stuck [unitNoun_link_none, unitNoun_link_some, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
