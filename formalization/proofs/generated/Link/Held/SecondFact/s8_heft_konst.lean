import proofs.generated.Link.Held.SecondFact.Common
import proofs.generated.Link.Held.SecondFact.s8_heft_konst_0

/-
Table `Held`, arm `s8/heft-konst/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Held
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/heft-konst/$` knows of the context of its gate. -/
noncomputable abbrev heft_konst_context : Knowledge := Knowledge.slotP store [true, true] «s8/heft-konst/$».row.k

theorem heft_konst_formula : store.env «s8/heft-konst/$».row.f = formula6 := bell6_formula

theorem heft_konst_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-konst/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s8/heft-konst/$».nomm := heft_konst_formula ▸ «s8/heft-konst/$».runs_nomm lib gul t hx

/-- **The second fact of `+heft-konst`** (generated): on the gate with the sample `[n]`, the Nock of the pill is `Held.heftKonst`. -/
theorem «s8/heft-konst».link (lib : Lib) {ctx : Noun} (hctx : fits store heft_konst_context ctx) (n : Noun) (hl1 : slot? 16383 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C n ctx)) formula6
      = some (Tone.zero (Held.heftKonst n 0).toNoun) := by
  link_no_info (
  intros
  all_goals (try link_norm [Cape.toNoun, slotLit])
  all_goals (try rw [heft_konst_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/heft-konst/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/heft-konst/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/heft-konst/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Cape.toNoun, slotLit]) <;> try link_simp [«s8/heft-konst/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, slotLit]) | link_context | link_split_if | (link_stuck [Cape.toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
