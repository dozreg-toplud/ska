import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_slot
import proofs.generated.Link.Ev.SecondFact.s8_ev_real
import proofs.generated.Link.Ev.SecondFact.s8_ev_jet

/-
Table `Ev`, arm `s8/ev/peak/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ev/peak/$` knows of the context of its gate. -/
noncomputable abbrev peak_context : Knowledge := Knowledge.slotP store [true, true] «s8/ev/peak/$».row.k

theorem peak_formula : store.env «s8/ev/peak/$».row.f = formula29 := bell29_formula

theorem peak_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/peak/$».row.k x) :
    minkR lib gul t x formula29 = nommG lib gul t x «s8/ev/peak/$».nomm := peak_formula ▸ «s8/ev/peak/$».runs_nomm lib gul t hx

/-- **The second fact of `+peak`** (generated): on the gate with the sample `[fol st]`, the Nock of the pill is `evPeak`. -/
theorem «s8/ev/peak».link (lib : Lib) {ctx : Noun} (hctx : fits store peak_context ctx) (D : Ana.EvDoor) (reg : Total.Regs) (fol : Noun) (st : Ana.EvSt FinMap) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (hsta : StaNo D) (hsrc : slot? 222 ctx = some D.src) (hhot : slot? 54 ctx = some (A 0)) (hbatt : slot? 214 ctx = some reg.batt.jugNoun) (hfit : fits store (Knowledge.slotP store [true, false, true] «s8/ev/peak/$».row.k) st.toNoun) (hfel : st.fel = 200000) :
    ∀ r, evPeak D fol st = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula29 (C (C fol st.toNoun) ctx)) formula29 = some (Tone.zero (C (A 1) (A r))) := by
  link_no_info (
  intro r he gul tr; unfold evPeak at he; intros
  all_goals (try rw [peak_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/peak/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, id, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/peak/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, id, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | ((try rw [EvVal.rest_fold]); link_rw («s8/ev/slot».link lib (D := D)) (first | assumption | (exact (show (1 : Nat) ≠ 0 by decide)) | prove_fits! | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/real».link lib (D := D) (reg := reg) (cod := true)) (first | assumption | rfl | (exact Ana.EvDoor.slot_noAx0 _ (v := EvVal.rest 1) (show (1 : Nat) ≠ 0 by decide) (by assumption)) | (refine ⟨?_, ?_, ?_⟩ <;> (exact Ana.EvDoor.slot_noAx0 _ (v := EvVal.rest 1) (show (1 : Nat) ≠ 0 by decide) (by assumption))) | prove_fits! | (simp [nock_exec, *]; done))) | ((try simp only [EvVal.pair_fold]); link_rw («s8/ev/jet».link lib (D := D) (reg := reg)) (first | assumption | rfl | (exact Ana.EvDoor.slot_noAx0 _ (v := EvVal.rest 1) (show (1 : Nat) ≠ 0 by decide) (by assumption)) | (refine ⟨?_, ?_, ?_⟩ <;> (exact Ana.EvDoor.slot_noAx0 _ (v := EvVal.rest 1) (show (1 : Nat) ≠ 0 by decide) (by assumption))) | prove_fits! | (simp [nock_exec, *]; done))) | ev_next | ev_ran | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, id, slotLit]) <;> try link_simp [«s8/ev/peak/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, id, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, id, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, id, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [id, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
