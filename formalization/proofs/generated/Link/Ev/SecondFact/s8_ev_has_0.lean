import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_get

/-
Table `Ev`, arm `s8/ev/has/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ev
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/ev/has/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev has_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s8/ev/has/$/^0/$».row.k

theorem has_trap_formula : store.env «s8/ev/has/$/^0/$».row.f = formula6 := bell6_formula

theorem has_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/has/$/^0/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s8/ev/has/$/^0/$».nomm := has_trap_formula ▸ «s8/ev/has/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+has`** (generated), in the call form: on its subject with the variables
`k d c` any nouns that are their encodings, where the model `Ana.evHasCD` returns, the Nock of the pill returns its value. -/
theorem «s8/ev/has/$/^0».link (lib : Lib) {ctx : Noun} (k : Cape) (d : Noun) (c : Nat) (hl1 : slot? 65535 ctx = some Pill.layer1) (h0 : c ≠ 0) :
    ∀ (x_k x_d x_c : Noun),
      fits store has_trap_context ctx →
      x_k = k.toNoun → x_d = d → x_c = (A c) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C (C x_k x_d) (C formula7 (C x_c ctx)))) formula6
        = some (Tone.zero (flag (Ana.evHasCD k d c))) := by
  link_no_info (
  fun_induction Ana.evHasCD k d c <;> intro x_k x_d x_c hctx hx_k hx_d hx_c gul tr <;> subst hx_k hx_d hx_c
  all_goals (
    have hmz := fun x (h : x ≠ 0) (h1 : x ≠ 1) => Nat.ne_of_gt (mas_pos x (by omega))
    have hcap57 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula57 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
        rw [← Compiler.capF_eq_cap, show formula57 = Pill.cap.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
    have hmas58 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula58 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
        obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
        rw [← Compiler.masF_eq_mas, show formula58 = Pill.mas.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h))
  all_goals (try rw [has_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/has/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Cape.toNoun, Ana.wut_evGet, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/has/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Cape.toNoun, Ana.wut_evGet, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := omega) [hcap57, hmas58, *]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Cape.toNoun, genNoun_fold, blob_fold]; done))) | (link_rw («s8/ev/get».link lib) (first | assumption | prove_fits! | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Cape.toNoun, Ana.wut_evGet, slotLit]) <;> try link_simp [«s8/ev/has/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Cape.toNoun, Ana.wut_evGet, slotLit]) | link_context | link_split_if | (link_stuck [Cape.toNoun, Ana.wut_evGet, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun, Ana.wut_evGet, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
