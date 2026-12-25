import proofs.generated.Link.SwitchChains.SecondFact.Common

/-
Table `SwitchChains`, arm `s7/pole/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SwitchChains
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s7/pole/$` knows of the context of its gate. -/
noncomputable abbrev pole_context : Knowledge := Knowledge.slotP store [true, true] «s7/pole/$».row.k

theorem pole_formula : store.env «s7/pole/$».row.f = formula8 := bell8_formula

theorem pole_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/pole/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s7/pole/$».nomm := pole_formula ▸ «s7/pole/$».runs_nomm lib gul t hx

/-- **The second fact of `+pole`** (generated): on the gate with the sample `[]`, the Nock of the pill is `pole`. -/
theorem «s7/pole».link (lib : Lib) {ctx : Noun} (hctx : fits store pole_context ctx) (sam : Noun) (hs : sam = C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0))))) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C sam ctx)) formula8
      = some (Tone.zero (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) := by
  link_no_info (
  have h11 := slot_of_fits (mkStore_ok _) hctx 507 sockArm (by rfl) (by kernel_rfl)
  have h10 := slot_of_fits (mkStore_ok _) hctx 506 capeArm (by rfl) (by kernel_rfl)
  subst hs; intros
  all_goals (try link_norm [])
  all_goals (try rw [pole_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s7/pole/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested])
  link_rounds 40 (any_goals (first | link_simp [«s7/pole/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested] | (rw [show formula42 = Pill.ident_mold.battery from rfl, bellBunt_ax lib (by assumption) h11 h10]) | (link_peek <;> (try link_norm []) <;> try link_simp [«s7/pole/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested]) | link_context | link_split_if | (link_stuck [])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all []))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
