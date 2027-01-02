import proofs.generated.Link.RegisterFast.SecondFact.Common
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_template
import proofs.generated.Link.RegisterFast.SecondFact.s8_fast_parent
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_9

/-
Table `RegisterFast`, arm `s8/register-fast/$@way1`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RegisterFast
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/register-fast/$@way1` knows of the context of its gate. -/
noncomputable abbrev register_fast_way1_context : Knowledge := Knowledge.slotP store [true, true] «s8/register-fast/$».row.k

theorem register_fast_way1_formula : store.env «s8/register-fast/$».row.f = formula8 := bell8_formula

theorem register_fast_way1_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-fast/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s8/register-fast/$».nomm := register_fast_way1_formula ▸ «s8/register-fast/$».runs_nomm lib gul t hx

/-- **The second fact of `+register-fast@way1`** (generated): on the gate with the sample `[clue prod reg]`, the Nock of the pill is `some`. -/
theorem «s8/register-fast@way1».link (lib : Lib) {ctx : Noun} (hctx : fits store register_fast_way1_context ctx) (clue prod : Sock) (reg : Total.Regs) (r0 : Bool × Total.Regs) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hl4 : slot? 2047 ctx = some Pill.layer4) (hlib : slot? 7 ctx = some Pill.lib) (hw : RfWayT reg 1 clue prod r0) :
    ∀ r, some r0 = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C (C clue.toNoun (C prod.toNoun reg.toNoun)) ctx)) formula8 = some (Tone.zero (C (flag r.1) r.2.toNoun)) := by
  link_no_info (
  obtain ⟨psc, hpsc, hdps⟩ := slot_some_of_fits (mkStore_ok _) (ax := 1019) (by rfl) (by rfl) hctx
  obtain ⟨psf, hpsf, hdpf⟩ := slot_some_of_fits (mkStore_ok _) (ax := 508) (by rfl) (by rfl) hctx
  have hfe : psf = formula12 := Eq.trans hdpf (by kernel_rfl)
  subst hfe
  obtain ⟨pss, hps⟩ := gate254 hpsf hpsc
  have hf3 := formula3_fold
  simp only [formula2_fold] at hf3
  have h_sane : ∀ (b : Nat) (bat gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C (A b) (C bat (C (A 7561588) Pill.layer4)))) formula13 = some (Tone.zero (flag (Total.saneTas b))) := fun b bat gul tr => by rw [show formula13 = rfSaneIn by kernel_rfl]; exact rfSane_link lib b bat gul tr
  have h_scot : ∀ (m : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula22 (C (C (A 25717) (A m)) Pill.layer4)) formula22 = some (Tone.zero (A (Total.scotUd m))) := fun m gul tr => by rw [show formula22 = rfScotBat by kernel_rfl]; exact rfScot_link lib m gul tr
  have hcap25 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
        minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula25 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
      rw [← Compiler.capF_eq_cap, show formula25 = Pill.cap.battery by kernel_rfl]
      exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
  (try (
    have h_fast_parent : ∀ (fol : Noun) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C fol ctx)) formula5
            = some (Tone.zero (unitNoun (unitNoun A) (Total.fastParent fol))) :=
        fun fol gul tr => «s8/fast-parent».link lib (ctx := ctx) (by prove_fits!) fol  gul tr
    (try simp only [safeN_eq, wut_eq_one, wut_eq_zero, wut_ne_one, wut_ne_zero, not_cell_eq] at h_fast_parent)
    skip))
  intro r he gul tr; cases he; rf_waysT hw; (all_goals (try (simp only [cat3_eq] at *))); intros
  all_goals (try rw [register_fast_way1_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/register-fast/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, cat3_eq, unitNoun, id, formula18, caAll_link, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula10, uniIn_link, formula11, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/register-fast/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, cat3_eq, unitNoun, id, formula18, caAll_link, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula10, uniIn_link, formula11, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit] | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := omega) [hcap25, *]) | (link_rw (soPull_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (end_link lib) (first | first | exact Hoon.BiteIs.cell _ _ | exact Or.inr ⟨rfl, rfl⟩ | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/register-template».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, nock_exec, *]; done))) | (link_rw («s8/fast-parent».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s8/register-fast/$/^9».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, nock_exec, *]; done))) | (link_rw (rfPull_link lib) (first | assumption | omega)) | (link_rw (h_sane) (first | assumption)) | (link_rw (h_scot) (first | assumption)) | (link_rw (rfGetJu_link lib) (first | assumption)) | (link_rw (rfHasBy_link lib) (first | assumption)) | (link_rw (rfUni_link lib) (first | assumption)) | (link_rw (rfTap_link lib) (first | assumption)) | (have hq := «s8/register-template».link lib (ctx := ctx) (by prove_fits!) _ _ _ _ hl2 hlib _ ‹Total.Regs.registerTemplate _ _ _ _ = some _› gul tr; exact congrArg (fun z => tbind z _) hq) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, cat3_eq, unitNoun, id, formula18, caAll_link, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula10, uniIn_link, formula11, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit]) <;> try link_simp [«s8/register-fast/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, cat3_eq, unitNoun, id, formula18, caAll_link, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula10, uniIn_link, formula11, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, cat3_eq, unitNoun, id, formula18, caAll_link, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula10, uniIn_link, formula11, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, cat3_eq, unitNoun, id, formula18, caAll_link, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula10, uniIn_link, formula11, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, cat3_eq, unitNoun, id, formula18, caAll_link, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula10, uniIn_link, formula11, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
