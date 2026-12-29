import proofs.generated.Link.WorkerRead.SecondFact.Common

/-
Table `WorkerRead`, arm `s6/axe-in-less-cape/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WorkerRead
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/axe-in-less-cape/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev axe_in_less_cape_trap_context : Knowledge := Knowledge.slotP store [true, true, true] «s6/axe-in-less-cape/$/^0/$».row.k

theorem axe_in_less_cape_trap_formula : store.env «s6/axe-in-less-cape/$/^0/$».row.f = formula5 := bell5_formula

theorem axe_in_less_cape_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/axe-in-less-cape/$/^0/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s6/axe-in-less-cape/$/^0/$».nomm := axe_in_less_cape_trap_formula ▸ «s6/axe-in-less-cape/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+axe-in-less-cape`** (generated), in the call form: on its subject with the variables
`axe less` any nouns that are their encodings, where the model `axeInCape` returns, the Nock of the pill returns its value. -/
theorem «s6/axe-in-less-cape/$/^0».link (lib : Lib) {ctx : Noun} (axe : Nat) (less : Cape) (hl1 : slot? 131071 ctx = some Pill.layer1) (h0 : axe ≠ 0) :
    ∀ (x_axe x_less : Noun),
      fits store axe_in_less_cape_trap_context ctx →
      x_axe = (A axe) → x_less = less.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C formula6 (C (C x_axe x_less) ctx))) formula5
        = some (Tone.zero (flag (axeInCape axe less))) := by
  link_no_info (
  fun_induction axeInCape axe less <;> intro x_axe x_less hctx hx_axe hx_less gul tr <;> subst hx_axe hx_less
  all_goals (
    have hmp : ∀ a, 2 ≤ a → ¬ mas a = 0 := fun a h => Nat.pos_iff_ne_zero.mp (mas_pos a h)
    have hc3 : ∀ a, 2 ≤ a → ¬ cap a = 2 → cap a = 3 := fun a h h2 => (Compiler.cap_cases a h).resolve_left h2
    have hcap10 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula10 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
        rw [← Compiler.capF_eq_cap, show formula10 = Pill.cap.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
    have hmas11 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula11 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
        obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
        rw [← Compiler.masF_eq_mas, show formula11 = Pill.mas.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h))
  all_goals (try rw [axe_in_less_cape_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/axe-in-less-cape/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, Cape.toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/axe-in-less-cape/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, Cape.toNoun, slotLit] | (simp (disch := first | omega | assumption | (apply hmp; omega)) [hcap10, hmas11, *]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Cape.toNoun, genNoun_fold, blob_fold]; done) | (first | omega | assumption | (apply hmp; omega)))) | (link_peek <;> (try link_norm [Cape.toNoun, slotLit]) <;> try link_simp [«s6/axe-in-less-cape/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, Cape.toNoun, slotLit]) | link_context | link_split_if | (link_stuck [Cape.toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.WorkerRead
end Link
end Formalization
