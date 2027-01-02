import proofs.generated.Link.Held.SecondFact.Common

/-
Table `Held`, arm `s8/cut-held/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/cut-held/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev cut_held_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s8/cut-held/$/^0/$».row.k

theorem cut_held_trap_formula : store.env «s8/cut-held/$/^0/$».row.f = formula2 := bell2_formula

theorem cut_held_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cut-held/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s8/cut-held/$/^0/$».nomm := cut_held_trap_formula ▸ «s8/cut-held/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+cut-held`** (generated), in the call form: on its subject with the variables
`h` any nouns that are their encodings, where the model `Held.stripHeld` returns, the Nock of the pill returns its value. -/
theorem «s8/cut-held/$/^0».link (lib : Lib) {ctx old0 h0 : Noun} (h : Cape) :
    ∀ (x_h : Noun),
      fits store cut_held_trap_context ctx →
      x_h = h.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C x_h (C formula3 (C (C old0 h0) ctx)))) formula2
        = some (Tone.zero (Held.stripHeld h).toNoun) := by
  link_no_info (
  fun_induction Held.stripHeld h <;> intro x_h hctx hx_h gul tr <;> subst hx_h
  all_goals (try rw [cut_held_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/cut-held/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s8/cut-held/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Cape.toNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Cape.toNoun]) <;> try link_simp [«s8/cut-held/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun]) | link_context | link_split_if | (link_stuck [Cape.toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
