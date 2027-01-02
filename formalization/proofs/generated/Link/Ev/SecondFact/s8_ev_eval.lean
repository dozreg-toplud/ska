import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_wide
import proofs.generated.Link.Ev.SecondFact.s8_ev_real
import proofs.generated.Link.Ev.SecondFact.s8_ev_firm
import proofs.generated.Link.Ev.SecondFact.s8_ev_peak
import proofs.generated.Link.Ev.SecondFact.s8_ev_sock_of
import proofs.generated.Link.Ev.SecondFact.s8_ev_spring_of
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11s
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11d
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11f
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11x
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11y
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_atom
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_cons
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_1
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_2
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_3
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_4
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_5
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_6
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_7
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_8
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_9
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_10
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_more

/-
Table `Ev`, arm `s8/ev/eval/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ev/eval/$` knows of the context of its gate. -/
noncomputable abbrev eval_context : Knowledge := Knowledge.slotP store [true, true] «s8/ev/eval/$».row.k

theorem eval_formula : store.env «s8/ev/eval/$».row.f = formula34 := bell34_formula

theorem eval_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/eval/$».row.k x) :
    minkR lib gul t x formula34 = nommG lib gul t x «s8/ev/eval/$».nomm := eval_formula ▸ «s8/ev/eval/$».runs_nomm lib gul t hx

/-- **The second fact of `+eval`** (generated): on the gate with the sample `[fol fel cor]`, the Nock of the pill is `evalTop`. -/
theorem «s8/ev/eval».link (lib : Lib) {ctx : Noun} (hctx : fits store eval_context ctx) (D : Ana.EvDoor) (reg : Total.Regs) (run : EvVal → Noun → Ana.EvSt FinMap → Ana.EvR FinMap EvVal) (fol : Noun) (cor : Bool) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (hsta : StaNo D) (hsrc : slot? 222 ctx = some D.src) (hkok : slot? 223 ctx = some D.kok.toNoun) (hhot : slot? 54 ctx = some (A 0)) (hbatt : slot? 214 ctx = some reg.batt.jugNoun) (hk : GoKeeps 200000 run) (hrun : GoRuns lib formula33 ctx 200000 run) (hfit : ∀ cor, fits store (Knowledge.slotP store [true, false, true] «s8/ev/peak/$».row.k) (Ana.EvSt.init 200000 cor : Ana.EvSt FinMap).toNoun) :
    ∀ r, evalTop D run fol 200000 cor = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula34 (C (C fol (C (A 200000) (flag cor))) ctx)) formula34 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have h_sya := fun (gul : Noun) (tr : Trace) => (show minkR lib gul tr Pill.layer2 formula49 = some (Tone.zero (C formula48 (C syBunt (C nlBat Pill.layer2)))) from syArm_link lib gul tr)
  have h_syg := fun (B gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula48 (C (C (A 1) (A 0)) (C B Pill.layer2))) formula48 = some (Tone.zero (Ana.Treap.setNoun (Ana.Treap.ins Ana.Treap.empty 1 : FinMap Nat Unit))) from sy_one_link lib B gul tr)
  have hv1 : (EvVal.rest 1).NoAx0 := (by decide : (1 : Nat) ≠ 0)
  have hs_f : EvOk 200000 (Ana.EvSt.init 200000 false : Ana.EvSt FinMap) := EvOk.init 200000 false
  have h_peak_f := fun (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula29 (C (C fol (C (A 200000) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) ctx)) formula29 = some (Tone.zero (C (A 1) (A 200000))) from by rw [← evInit_false]; exact «s8/ev/peak».link lib (by prove_fits!) D reg fol (Ana.EvSt.init 200000 false) hsuk hreg hlib hchain hl1 hl2 hsta hsrc hhot hbatt (hfit false) rfl _ (evPeak_fel D fol _) gul tr)
  have h_go_f := fun (r : Ana.EvRan FinMap EvVal) (e : run (EvVal.rest 1) fol (Ana.EvSt.init 200000 false) = some r) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula33 (C (C (C (A 114) (A 1)) (C fol (C (A 200000) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))) ctx)) formula33 = some (Tone.zero (r.toNoun EvVal.toNoun)) from by rw [← evInit_false]; exact hrun _ _ _ _ e hv1 hs_f gul tr)
  have hs_t : EvOk 200000 (Ana.EvSt.init 200000 true : Ana.EvSt FinMap) := EvOk.init 200000 true
  have h_peak_t := fun (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula29 (C (C fol (C (A 200000) (C (A 1) (C (Ana.Treap.setNoun (Ana.Treap.ins Ana.Treap.empty 1 : FinMap Nat Unit)) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) ctx)) formula29 = some (Tone.zero (C (A 1) (A 200000))) from by rw [← evInit_true]; exact «s8/ev/peak».link lib (by prove_fits!) D reg fol (Ana.EvSt.init 200000 true) hsuk hreg hlib hchain hl1 hl2 hsta hsrc hhot hbatt (hfit true) rfl _ (evPeak_fel D fol _) gul tr)
  have h_go_t := fun (r : Ana.EvRan FinMap EvVal) (e : run (EvVal.rest 1) fol (Ana.EvSt.init 200000 true) = some r) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula33 (C (C (C (A 114) (A 1)) (C fol (C (A 200000) (C (A 1) (C (Ana.Treap.setNoun (Ana.Treap.ins Ana.Treap.empty 1 : FinMap Nat Unit)) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))) ctx)) formula33 = some (Tone.zero (r.toNoun EvVal.toNoun)) from by rw [← evInit_true]; exact hrun _ _ _ _ e hv1 hs_t gul tr)
  (try (
    have h_wide : ∀ (v : EvVal) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C v.toNoun ctx)) formula12
            = some (Tone.zero (flag (Ana.evWide v))) :=
        fun v gul tr => «s8/ev/wide».link lib (ctx := ctx) (by prove_fits!) v (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [Ana.evWideMax] at h_wide)
    skip))
  intro r he gul tr; cases cor <;> unfold evalTop at he; intros
  all_goals (try rw [eval_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/eval/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvEnd.toNoun, EvVal.toNoun, evSt_eta, unitNoun_link_none, unitNoun_link_some, formula50, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/eval/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvEnd.toNoun, EvVal.toNoun, evSt_eta, unitNoun_link_none, unitNoun_link_some, formula50, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (sub_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/wide».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11s».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11d».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11f».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11x».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11y».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@atom».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@cons».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@0».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@1».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@2».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@3».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@4».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@5».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@6».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@7».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@8».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@9».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@10».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@more».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw (h_peak_f) (skip)) | (link_rw (h_peak_t) (skip)) | (link_rw (h_go_f) (assumption)) | (link_rw (h_go_t) (assumption)) | (link_rw («s8/ev/real».link lib (D := D) (reg := reg) (cod := false)) (first | assumption | rfl | prove_fits! | go_ok | (refine EvOk.pins (g := 200000) ?_; go_ok; done) | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/firm».link lib (D := D) (reg := reg)) (first | assumption | rfl | prove_fits! | go_ok | (refine EvOk.pins (g := 200000) ?_; go_ok; done) | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/sock-of».link lib (D := D)) (first | assumption | rfl | prove_fits! | go_ok | (refine EvOk.pins (g := 200000) ?_; go_ok; done) | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/spring-of».link lib) (first | assumption | rfl | prove_fits! | go_ok | (refine EvOk.pins (g := 200000) ?_; go_ok; done) | (simp [nock_exec, *]; done))) | (link_rw (sub_link lib) (go_fel)) | (rename Ana.evWide _ = _ => hw_; simp only [hw_]) | ev_next | ev_ran | ev_bool | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, EvEnd.toNoun, EvVal.toNoun, evSt_eta, unitNoun_link_none, unitNoun_link_some, formula50, slotLit]) <;> try link_simp [«s8/ev/eval/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvEnd.toNoun, EvVal.toNoun, evSt_eta, unitNoun_link_none, unitNoun_link_some, formula50, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, EvEnd.toNoun, EvVal.toNoun, evSt_eta, unitNoun_link_none, unitNoun_link_some, formula50, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, EvEnd.toNoun, EvVal.toNoun, evSt_eta, unitNoun_link_none, unitNoun_link_some, formula50, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [EvEnd.toNoun, EvVal.toNoun, evSt_eta, unitNoun_link_none, unitNoun_link_some, formula50, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
