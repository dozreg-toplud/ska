import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_slot
import proofs.generated.Link.Ev.SecondFact.s8_ev_shape
import proofs.generated.Link.Ev.SecondFact.s8_ev_wide
import proofs.generated.Link.Ev.SecondFact.s8_ev_edit
import proofs.generated.Link.Ev.SecondFact.s8_ev_real
import proofs.generated.Link.Ev.SecondFact.s8_ev_flag
import proofs.generated.Link.Ev.SecondFact.s8_ev_cell
import proofs.generated.Link.Ev.SecondFact.s8_ev_jet
import proofs.generated.Link.Ev.SecondFact.s8_ev_sock_of
import proofs.generated.Link.Ev.SecondFact.s8_ev_bat_core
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

/-
Table `Ev`, arm `s8/ev/go/$@more`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ev/go/$@more` knows of the context of its gate. -/
noncomputable abbrev go_more_context : Knowledge := Knowledge.slotP store [true, true] «s8/ev/go/$».row.k

theorem go_more_formula : store.env «s8/ev/go/$».row.f = formula33 := bell33_formula

theorem go_more_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/go/$».row.k x) :
    minkR lib gul t x formula33 = nommG lib gul t x «s8/ev/go/$».nomm := go_more_formula ▸ «s8/ev/go/$».runs_nomm lib gul t hx

/-- **The second fact of `+go@more`** (generated): on the gate with the sample `[s f st]`, the Nock of the pill is `goTop`. -/
theorem «s8/ev/go@more».link (lib : Lib) {ctx : Noun} (hctx : fits store go_more_context ctx) (D : Ana.EvDoor) (reg : Total.Regs) (run : EvVal → Noun → Ana.EvSt FinMap → Ana.EvR FinMap EvVal) (g : Nat) (s : EvVal) (n : Nat) (t : Noun) (st : Ana.EvSt FinMap) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (hsta : StaNo D) (hsrc : slot? 222 ctx = some D.src) (hkok : slot? 223 ctx = some D.kok.toNoun) (hhot : slot? 54 ctx = some (A 0)) (hbatt : slot? 214 ctx = some reg.batt.jugNoun) (hk : GoKeeps g run) (hrun : GoRuns lib formula33 ctx g run) (hv : s.NoAx0) (hst : EvOk (g + 1) st) :
    ∀ r, goTop D run s (C (A (n + 12)) t) st = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula33 (C (C s.toNoun (C (C (A (n + 12)) t) st.toNoun)) ctx)) formula33 = some (Tone.zero (r.toNoun EvVal.toNoun)) := by
  link_no_info (
  (try (
    have h_slot : ∀ (D : Ana.EvDoor) (v : EvVal) (b : Nat) (st : Ana.EvSt FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C (C v.toNoun (C (A b) st.toNoun)) ctx)) formula9
            = some (Tone.zero ((D.slot v b st).toNoun EvVal.toNoun)) :=
        fun D v b st gul tr => «s8/ev/slot».link lib (ctx := ctx) (by prove_fits!) D v b st (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  (try (
    have h_wide : ∀ (v : EvVal) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C v.toNoun ctx)) formula12
            = some (Tone.zero (flag (Ana.evWide v))) :=
        fun v gul tr => «s8/ev/wide».link lib (ctx := ctx) (by prove_fits!) v (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [Ana.evWideMax] at h_wide)
    skip))
  (try (
    have h_edit : ∀ (D : Ana.EvDoor) (v : EvVal) (b : Nat) (new : EvVal) (st : Ana.EvSt FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (C v.toNoun (C (A b) (C new.toNoun st.toNoun))) ctx)) formula14
            = some (Tone.zero ((D.edit v b new st).toNoun EvVal.toNoun)) :=
        fun D v b new st gul tr => «s8/ev/edit».link lib (ctx := ctx) (by prove_fits!) D v b new st (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  (try (
    have h_ev_bat_core : ∀ (cor : Sock) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula32 (C cor.toNoun ctx)) formula32
            = some (Tone.zero (unitNoun id (Ana.evBat cor))) :=
        fun cor gul tr => «s8/ev-bat@core».link lib (ctx := ctx) (by prove_fits!) cor (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [Sock.toNoun_void, Sock.toNoun_mk, unitNoun_link_none, unitNoun_link_some, Tag.void, id] at h_ev_bat_core)
    skip))
  intro r he gul tr; unfold goTop at he; intros
  all_goals (try rw [go_more_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/go/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, evSt_eta, formula38, putIn_link, putInT_link, formula36, hasIn_link, hasInT_link, formula64, formula39, getBy_link, getByT_link, formula37, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/go/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, evSt_eta, formula38, putIn_link, putInT_link, formula36, hasIn_link, hasInT_link, formula64, formula39, getBy_link, getByT_link, formula37, putBy_link, putByT_link, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (dec_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/slot».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/shape».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/wide».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/edit».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/real».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/flag».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/cell».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/jet».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/sock-of».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev-bat@core».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rw («s8/ev/go@11s».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11d».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11f».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11x».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@11y».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@atom».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@cons».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@0».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@1».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@2».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@3».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@4».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@5».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@6».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@7».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@8».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@9».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (link_rw («s8/ev/go@10».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [EvVal.toNoun, nock_exec, *]; done))) | (dsimp only [goStep] at *) | ev_test | (link_rw (GoRuns.run hrun) (first | assumption | rfl | (simp only [EvVal.toNoun]; done) | go_ok)) | (link_rw (putNat_link lib) (skip)) | ev_next | ev_bool | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, EvVal.toNoun, evSt_eta, formula38, putIn_link, putInT_link, formula36, hasIn_link, hasInT_link, formula64, formula39, getBy_link, getByT_link, formula37, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s8/ev/go/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, evSt_eta, formula38, putIn_link, putInT_link, formula36, hasIn_link, hasInT_link, formula64, formula39, getBy_link, getByT_link, formula37, putBy_link, putByT_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, EvVal.toNoun, evSt_eta, formula38, putIn_link, putInT_link, formula36, hasIn_link, hasInT_link, formula64, formula39, getBy_link, getByT_link, formula37, putBy_link, putByT_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, EvVal.toNoun, evSt_eta, formula38, putIn_link, putInT_link, formula36, hasIn_link, hasInT_link, formula64, formula39, getBy_link, getByT_link, formula37, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [EvVal.toNoun, evSt_eta, formula38, putIn_link, putInT_link, formula36, hasIn_link, hasInT_link, formula64, formula39, getBy_link, getByT_link, formula37, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
