import proofs.generated.Link.RunShape.SecondFact.Common

/-
Table `RunShape`, arm `s6/comp/$/laze-from-sure/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RunShape
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/laze-from-sure/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev laze_from_sure_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/comp/$/laze-from-sure/$/^2/$».row.k

theorem laze_from_sure_trap_formula : store.env «s6/comp/$/laze-from-sure/$/^2/$».row.f = formula40 := bell40_formula

theorem laze_from_sure_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-from-sure/$/^2/$».row.k x) :
    minkR lib gul t x formula40 = nommG lib gul t x «s6/comp/$/laze-from-sure/$/^2/$».nomm := laze_from_sure_trap_formula ▸ «s6/comp/$/laze-from-sure/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+laze-from-sure`** (generated), in the call form: on its subject with the variables
`axe ned` any nouns that are their encodings, where the model `fromOrd` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/laze-from-sure/$/^2».link (lib : Lib) {ctx sur : Noun} (axe : Nat) (ned : NeedOrd) (hl1 : slot? 2097151 ctx = some Pill.layer1) :
    ∀ (rs : NeedOrd) (x_axe x_ned : Noun),
      fits store laze_from_sure_trap_context ctx → fromOrd axe ned = some rs →
      x_axe = (A axe) → x_ned = ned.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula40 (C x_ned (C formula41 (C (C x_axe sur) ctx)))) formula40
        = some (Tone.zero rs.toNoun) := by
  link_no_info (
  fun_induction fromOrd axe ned <;> intro rs x_axe x_ned hctx he hx_axe hx_ned gul tr <;> subst hx_axe hx_ned
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    have hmp : ∀ a, 2 ≤ a → ¬ mas a = 0 := fun a h => Nat.pos_iff_ne_zero.mp (mas_pos a h)
    have hc3 : ∀ a, 2 ≤ a → ¬ cap a = 2 → cap a = 3 := fun a h h2 => (Compiler.cap_cases a h).resolve_left h2
    have hmas92 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula92 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
        obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
        rw [← Compiler.masF_eq_mas, show formula92 = Pill.mas.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h)
    have hcap93 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula93 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
        rw [← Compiler.capF_eq_cap, show formula93 = Pill.cap.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [laze_from_sure_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/laze-from-sure/$/^2/$».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row86/».nomm, «row87/».nomm, «row88/».nomm, «row89/».nomm, «row137/».nomm, «row138/».nomm, formula0_fold, formula1_fold, formula85_fold, formula89_fold, formula2_fold, formula88_fold, formula3_fold, formula87_fold, formula4_fold, formula86_fold, formula5_fold, formula84_fold, formula6_fold, formula7_fold, formula83_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula79_fold, formula80_fold, formula81_fold, formula82_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula50_fold, formula51_fold, formula75_fold, formula52_fold, formula53_fold, formula54_fold, formula55_fold, formula56_fold, formula73_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula64_fold, formula65_fold, formula130_fold, formula66_fold, formula67_fold, formula68_fold, formula133_fold, formula69_fold, formula70_fold, formula71_fold, formula72_fold, formula135_fold, formula136_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula64_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/laze-from-sure/$/^2/$».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row86/».nomm, «row87/».nomm, «row88/».nomm, «row89/».nomm, «row137/».nomm, «row138/».nomm, formula0_fold, formula1_fold, formula85_fold, formula89_fold, formula2_fold, formula88_fold, formula3_fold, formula87_fold, formula4_fold, formula86_fold, formula5_fold, formula84_fold, formula6_fold, formula7_fold, formula83_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula79_fold, formula80_fold, formula81_fold, formula82_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula50_fold, formula51_fold, formula75_fold, formula52_fold, formula53_fold, formula54_fold, formula55_fold, formula56_fold, formula73_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula64_fold, formula65_fold, formula130_fold, formula66_fold, formula67_fold, formula68_fold, formula133_fold, formula69_fold, formula70_fold, formula71_fold, formula72_fold, formula135_fold, formula136_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula64_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit] | (rw [row73_runs_nomm lib _ _ (by prove_fits)]) | (rw [row75_runs_nomm lib _ _ (by prove_fits)]) | (rw [row76_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row79_runs_nomm lib _ _ (by prove_fits)]) | (rw [row80_runs_nomm lib _ _ (by prove_fits)]) | (rw [row81_runs_nomm lib _ _ (by prove_fits)]) | (rw [row82_runs_nomm lib _ _ (by prove_fits)]) | (rw [row83_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row85_runs_nomm lib _ _ (by prove_fits)]) | (rw [row86_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row89_runs_nomm lib _ _ (by prove_fits)]) | (rw [row137_runs_nomm lib _ _ (by prove_fits)]) | (rw [row138_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := first | omega | assumption | (apply hmp; omega)) [hmas92, hcap93, *]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done) | (first | omega | assumption | (apply hmp; omega)))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]) <;> try link_simp [«s6/comp/$/laze-from-sure/$/^2/$».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row86/».nomm, «row87/».nomm, «row88/».nomm, «row89/».nomm, «row137/».nomm, «row138/».nomm, formula0_fold, formula1_fold, formula85_fold, formula89_fold, formula2_fold, formula88_fold, formula3_fold, formula87_fold, formula4_fold, formula86_fold, formula5_fold, formula84_fold, formula6_fold, formula7_fold, formula83_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula79_fold, formula80_fold, formula81_fold, formula82_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula50_fold, formula51_fold, formula75_fold, formula52_fold, formula53_fold, formula54_fold, formula55_fold, formula56_fold, formula73_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula64_fold, formula65_fold, formula130_fold, formula66_fold, formula67_fold, formula68_fold, formula133_fold, formula69_fold, formula70_fold, formula71_fold, formula72_fold, formula135_fold, formula136_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula64_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]))
  all_goals (try grind)
  )

end Gen.RunShape
end Link
end Formalization
