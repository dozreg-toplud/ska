import proofs.generated.Link.Held.SecondFact.Common

/-
Table `Held`, arm `s8/slot-held/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/slot-held/$` knows of the context of its gate. -/
noncomputable abbrev slot_held_context : Knowledge := Knowledge.slotP store [true, true] «s8/slot-held/$».row.k

theorem slot_held_formula : store.env «s8/slot-held/$».row.f = formula0 := bell0_formula

theorem slot_held_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/slot-held/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s8/slot-held/$».nomm := slot_held_formula ▸ «s8/slot-held/$».runs_nomm lib gul t hx

/-- **The second fact of `+slot-held`** (generated): on the gate with the sample `[c axe]`, the Nock of the pill is `Held.slotHeld`. -/
theorem «s8/slot-held».link (lib : Lib) {ctx : Noun} (hctx : fits store slot_held_context ctx) (c : Cape) (axe : Nat) (hl1 : slot? 16383 ctx = some Pill.layer1) :
    ∀ r, Held.slotHeld c axe = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C c.toNoun (A axe)) ctx)) formula0 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have hcap21 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
        minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula21 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
      rw [← Compiler.capF_eq_cap, show formula21 = Pill.cap.battery by kernel_rfl]
      exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
  have hmas22 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
        minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula22 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
      obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
      rw [← Compiler.masF_eq_mas, show formula22 = Pill.mas.battery by kernel_rfl]
      exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h)
  fun_induction Held.slotHeld c axe <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [slot_held_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/slot-held/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/slot-held/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := omega) [hcap21, hmas22, *]) | (link_peek <;> (try link_norm [Cape.toNoun, slotLit]) <;> try link_simp [«s8/slot-held/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Cape.toNoun, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [Cape.toNoun, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [Cape.toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
