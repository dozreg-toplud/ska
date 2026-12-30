import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s7/jmp/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s7/jmp/$` knows of the context of its gate. -/
noncomputable abbrev jmp_context : Knowledge := Knowledge.slotP store [true, true] «s7/jmp/$».row.k

theorem jmp_formula : store.env «s7/jmp/$».row.f = formula0 := bell0_formula

theorem jmp_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s7/jmp/$».nomm := jmp_formula ▸ «s7/jmp/$».runs_nomm lib gul t hx

/-- **The second fact of `+jmp`** (generated): on the gate with the sample `[]`, the Nock of the pill is `jmp`. -/
theorem «s7/jmp».link (lib : Lib) {ctx : Noun} (hctx : fits store jmp_context ctx) (sam : Noun) (hs : sam = C (A 0) (A 0)) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C sam ctx)) formula0
      = some (Tone.zero (C (A 0) (A 0))) := by
  link_no_info (
  subst hs; intros
  all_goals (try link_norm [])
  all_goals (try rw [jmp_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s7/jmp/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested])
  link_rounds 40 (any_goals (first | link_simp [«s7/jmp/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested] | (rw [row23_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm []) <;> try link_simp [«s7/jmp/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested]) | link_context | link_split_if | (link_stuck [])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all []))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
