import proofs.generated.Link.Held.SecondFact.Common

/-
Table `Held`, arm `s8/heft-konst/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/heft-konst/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev heft_konst_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s8/heft-konst/$/^0/$».row.k

theorem heft_konst_trap_formula : store.env «s8/heft-konst/$/^0/$».row.f = formula5 := bell5_formula

theorem heft_konst_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-konst/$/^0/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s8/heft-konst/$/^0/$».nomm := heft_konst_trap_formula ▸ «s8/heft-konst/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+heft-konst`** (generated), in the call form: on its subject with the variables
`n d` any nouns that are their encodings, where the model `Held.heftKonst` returns, the Nock of the pill returns its value. -/
theorem «s8/heft-konst/$/^0».link (lib : Lib) {ctx : Noun} (n : Noun) (d : Nat) (hl1 : slot? 16383 ctx = some Pill.layer1) :
    ∀ (x_n x_d : Noun),
      fits store heft_konst_trap_context ctx →
      x_n = n → x_d = (A d) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C x_d (C formula6 (C x_n ctx)))) formula5
        = some (Tone.zero (Held.heftKonst n d).toNoun) := by
  link_no_info (
  fun_induction Held.heftKonst n d <;> intro x_n x_d hctx hx_n hx_d gul tr <;> subst hx_n hx_d
  all_goals (try rw [heft_konst_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/heft-konst/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, formula23, gth_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/heft-konst/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, formula23, gth_link, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Cape.toNoun, formula23, gth_link, slotLit]) <;> try link_simp [«s8/heft-konst/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, formula23, gth_link, slotLit]) | link_context | link_split_if | (link_stuck [Cape.toNoun, formula23, gth_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun, formula23, gth_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
