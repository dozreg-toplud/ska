import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_code_0

/-
Table `Ev`, arm `s8/ev/code/$@pass`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ev/code/$@pass` knows of the context of its gate. -/
noncomputable abbrev code_pass_context : Knowledge := Knowledge.slotP store [true, true] «s8/ev/code/$».row.k

theorem code_pass_formula : store.env «s8/ev/code/$».row.f = formula19 := bell19_formula

theorem code_pass_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/code/$».row.k x) :
    minkR lib gul t x formula19 = nommG lib gul t x «s8/ev/code/$».nomm := code_pass_formula ▸ «s8/ev/code/$».runs_nomm lib gul t hx

/-- **The second fact of `+code@pass`** (generated): on the gate with the sample `[a cal]`, the Nock of the pill is `codePass`. -/
theorem «s8/ev/code@pass».link (lib : Lib) {ctx : Noun} (hctx : fits store code_pass_context ctx) (D : Ana.EvDoor) (reg : Total.Regs) (cal : FinMap Nat Unit) (up : Nat → Option Bool) (a : Nat) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (hup : UpRuns lib formula19 ctx cal up) (h0 : a ≠ 0) :
    ∀ r, codePass D cal up a = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula19 (C (C (A a) (Ana.Treap.setNoun cal)) ctx)) formula19 = some (Tone.zero (flag r)) := by
  link_no_info (
  intro r he gul tr; unfold codePass at he; intros
  all_goals (try rw [code_pass_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/code/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/code/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/ev/code/$/^0».link lib (D := D) (reg := reg) (up := up) (r := a) (n := 1)) (first | assumption | prove_fits | rfl | decide | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, slotLit]) <;> try link_simp [«s8/ev/code/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
