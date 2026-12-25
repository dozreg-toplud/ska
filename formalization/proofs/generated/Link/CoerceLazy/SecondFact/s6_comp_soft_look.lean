import proofs.generated.Link.CoerceLazy.SecondFact.Common
import proofs.generated.Link.CoerceLazy.SecondFact.s6_gep

/-
Table `CoerceLazy`, arm `s6/comp/$/soft-look/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceLazy
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/soft-look/$` knows of the context of its gate. -/
noncomputable abbrev soft_look_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-look/$».row.k

theorem soft_look_formula : store.env «s6/comp/$/soft-look/$».row.f = formula1 := bell1_formula

theorem soft_look_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-look/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s6/comp/$/soft-look/$».nomm := soft_look_formula ▸ «s6/comp/$/soft-look/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-look`** (generated): on the gate with the sample `[p lok]`, the Nock of the pill is `softLook`. -/
theorem «s6/comp/$/soft-look».link (lib : Lib) {ctx : Noun} (hctx : fits store soft_look_context ctx) (p : SoftPart) (lok : S) (hl2 : slot? 1048575 ctx = some Pill.layer2) (hl1 : slot? 2097151 ctx = some Pill.layer1) :
    ∀ r, softLook p lok = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C (softPartNoun p) (HoonSet.toNoun lok)) ctx)) formula1 = some (Tone.zero (flag r)) := by
  link_no_info (
  intro r he gul tr; obtain ⟨po, pn, pp⟩ := p; simp only [softLook] at he; rcases (Nat.eq_zero_or_pos pn).symm with h0 | h0; (focus (replace h0 : ¬ pn = 0 := (by omega); simp only [h0, ↓reduceIte] at he; obtain ⟨y, hy, hyd⟩ := slot_some_of_fits (mkStore_ok _) (ax := 31) (by rfl) (by rfl) hctx; have hz := slot_of_fits (mkStore_ok _) hyd 358358 (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (store.env «s6/gep/$».row.f)) (C (A 0) (A 1))))) (by rfl) (by kernel_rfl); have hh := allIn_link lib _ lok r (gp := lookGate) (gs := A 0) (gc := C formula1 (C (C (C (A po) (C (A pn) (A pp))) (HoonSet.toNoun lok)) ctx)) (ib := Pill.in.battery) (cx := Pill.layer2) he (fun a _ b hb => by obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb; cases d <;> first | exact softLook_gate_none hy hz (gf := formula0) (t := C (A 0) (A 0)) (by simp [nock_exec, gep_formula]) (nock_of_minkR («s6/gep».link lib (ctx := y) (le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) hyd) pp a (by link_part) (by link_part) _ hd (A 0) [])) | exact softLook_gate_some hy hz (gf := formula0) (t := C (A 0) (A 0)) (by simp [nock_exec, gep_formula]) (nock_of_minkR («s6/gep».link lib (ctx := y) (le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) hyd) pp a (by link_part) (by link_part) _ hd (A 0) []))) gul tr; rw [soft_look_runs_nomm lib _ _ (by prove_fits)]; have h0s : ¬ 0 = pn := fun e => h0 e.symm; link_simp [«s6/comp/$/soft-look/$».nomm, softPartNoun_mk, slotLit]; try exact hh)); (simp only [h0, ↓reduceIte, Option.some.injEq] at he; subst he; subst h0); intros
  all_goals (try rw [soft_look_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-look/$».nomm, «row38/».nomm, «row39/».nomm, «row52/».nomm, «row53/».nomm, «row54/».nomm, «row55/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row73/».nomm, «row81/».nomm, «row84/».nomm, «row85/».nomm, «row87/».nomm, «row96/».nomm, formula0_fold, formula1_fold, formula52_fold, formula2_fold, formula3_fold, formula39_fold, formula4_fold, formula53_fold, formula54_fold, formula5_fold, formula55_fold, formula6_fold, formula56_fold, formula7_fold, formula57_fold, formula8_fold, formula58_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula85_fold, formula86_fold, formula81_fold, formula84_fold, formula101_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, softPartNoun_mk, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-look/$».nomm, «row38/».nomm, «row39/».nomm, «row52/».nomm, «row53/».nomm, «row54/».nomm, «row55/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row73/».nomm, «row81/».nomm, «row84/».nomm, «row85/».nomm, «row87/».nomm, «row96/».nomm, formula0_fold, formula1_fold, formula52_fold, formula2_fold, formula3_fold, formula39_fold, formula4_fold, formula53_fold, formula54_fold, formula5_fold, formula55_fold, formula6_fold, formula56_fold, formula7_fold, formula57_fold, formula8_fold, formula58_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula85_fold, formula86_fold, formula81_fold, formula84_fold, formula101_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, softPartNoun_mk, slotLit] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row52_runs_nomm lib _ _ (by prove_fits)]) | (rw [row53_runs_nomm lib _ _ (by prove_fits)]) | (rw [row54_runs_nomm lib _ _ (by prove_fits)]) | (rw [row55_runs_nomm lib _ _ (by prove_fits)]) | (rw [row56_runs_nomm lib _ _ (by prove_fits)]) | (rw [row57_runs_nomm lib _ _ (by prove_fits)]) | (rw [row58_runs_nomm lib _ _ (by prove_fits)]) | (rw [row73_runs_nomm lib _ _ (by prove_fits)]) | (rw [row81_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row85_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row96_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, softPartNoun_mk, slotLit]) <;> try link_simp [«s6/comp/$/soft-look/$».nomm, «row38/».nomm, «row39/».nomm, «row52/».nomm, «row53/».nomm, «row54/».nomm, «row55/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row73/».nomm, «row81/».nomm, «row84/».nomm, «row85/».nomm, «row87/».nomm, «row96/».nomm, formula0_fold, formula1_fold, formula52_fold, formula2_fold, formula3_fold, formula39_fold, formula4_fold, formula53_fold, formula54_fold, formula5_fold, formula55_fold, formula6_fold, formula56_fold, formula7_fold, formula57_fold, formula8_fold, formula58_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula85_fold, formula86_fold, formula81_fold, formula84_fold, formula101_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, softPartNoun_mk, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, softPartNoun_mk, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, softPartNoun_mk, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [softPartNoun_mk, slotLit]))
  all_goals (try grind)
  )

end Gen.CoerceLazy
end Link
end Formalization
