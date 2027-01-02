import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_chain_cape

/-
Table `Ev`, arm `s8/ev/code/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ev/code/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev code_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s8/ev/code/$/^0/$».row.k

theorem code_trap_formula : store.env «s8/ev/code/$/^0/$».row.f = formula18 := bell18_formula

theorem code_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/code/$/^0/$».row.k x) :
    minkR lib gul t x formula18 = nommG lib gul t x «s8/ev/code/$/^0/$».nomm := code_trap_formula ▸ «s8/ev/code/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+code`** (generated), in the call form: on its subject with the variables
`r n a cal` any nouns that are their encodings, where the model `Ana.EvDoor.codeWalk` returns, the Nock of the pill returns its value. -/
theorem «s8/ev/code/$/^0».link (lib : Lib) {ctx : Noun} (D : Ana.EvDoor) (reg : Total.Regs) (cal : FinMap Nat Unit) (up : Nat → Option Bool) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (hup : UpRuns lib formula19 ctx cal up) (h0 : r ≠ 0) (hn : n ≠ 0) :
    ∀ (rs : Bool) (x_r x_n x_a x_cal : Noun),
      fits store code_trap_context ctx → D.codeWalk cal up n r = some rs →
      x_r = (A r) → x_n = (A n) → x_a = (A a) → x_cal = (Ana.Treap.setNoun cal) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula18 (C x_r (C x_n (C formula19 (C (C x_a x_cal) ctx))))) formula18
        = some (Tone.zero (flag rs)) := by
  link_no_info (
  fun_induction D.codeWalk cal up n r <;> intro rs x_r x_n x_a x_cal hctx he hx_r hx_n hx_a hx_cal gul tr <;> subst hx_r hx_n hx_a hx_cal
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    try rw [hchain] at *
    have hpz : ∀ (x y : Nat), x ≠ 0 → y ≠ 0 → peg x y ≠ 0 := fun x y h h1 => Ana.peg_ne_zero h h1
    have hcap57 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula57 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
        rw [← Compiler.capF_eq_cap, show formula57 = Pill.cap.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
    have hmas58 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula58 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
        obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
        rw [← Compiler.masF_eq_mas, show formula58 = Pill.mas.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [code_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/code/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, unitNoun_link_none, unitNoun_link_some, pegF_eq_peg, hasAx_link, formula51, formula56, formula36, hasIn_link, hasInT_link, formula62, formula63, caAll_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/code/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, unitNoun_link_none, unitNoun_link_some, pegF_eq_peg, hasAx_link, formula51, formula56, formula36, hasIn_link, hasInT_link, formula62, formula63, caAll_link, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := omega) [hcap57, hmas58, *]) | (link_rw (peg_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw (soPull_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (caLot_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (ev_step <;> (try subst_vars) <;> (try simp only [Nat.not_lt] at *) <;> (try (rename (_ < 2) => h2_; have h1_ : _ = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2_) (Nat.pos_of_ne_zero h0); subst h1_)) <;> (try (rename (2 ≤ _) => h2_; have h1_ := Nat.ne_of_lt h2_; have hm_ := Nat.ne_of_gt (mas_pos _ h2_); have hc_ := Ana.cap_ne_zero _ h2_))) | (link_rw («s8/chain-cape».link lib) (first | assumption | prove_fits! | link_part | (simp [nock_exec, *]; done))) | (link_rw (UpRuns.run hup) (first | assumption | (exact hpz _ _ (by assumption) (by decide)))) | (link_peek <;> (try link_norm [unitNoun_link_none, unitNoun_link_some, pegF_eq_peg, hasAx_link, formula51, formula56, formula36, hasIn_link, hasInT_link, formula62, formula63, caAll_link, slotLit]) <;> try link_simp [«s8/ev/code/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, unitNoun_link_none, unitNoun_link_some, pegF_eq_peg, hasAx_link, formula51, formula56, formula36, hasIn_link, hasInT_link, formula62, formula63, caAll_link, slotLit]) | link_context | link_split_if | (link_stuck [unitNoun_link_none, unitNoun_link_some, pegF_eq_peg, hasAx_link, formula51, formula56, formula36, hasIn_link, hasInT_link, formula62, formula63, caAll_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, pegF_eq_peg, hasAx_link, formula51, formula56, formula36, hasIn_link, hasInT_link, formula62, formula63, caAll_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
