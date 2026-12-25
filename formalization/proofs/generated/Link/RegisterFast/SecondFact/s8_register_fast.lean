import proofs.generated.Link.RegisterFast.SecondFact.Common
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_template
import proofs.generated.Link.RegisterFast.SecondFact.s8_fast_parent
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_9
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way0
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way1
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way2
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way3
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way4
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way5
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way6
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_way7

/-
Table `RegisterFast`, arm `s8/register-fast/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/register-fast/$` knows of the context of its gate. -/
noncomputable abbrev register_fast_context : Knowledge := Knowledge.slotP store [true, true] «s8/register-fast/$».row.k

theorem register_fast_formula : store.env «s8/register-fast/$».row.f = formula8 := bell8_formula

theorem register_fast_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-fast/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s8/register-fast/$».nomm := register_fast_formula ▸ «s8/register-fast/$».runs_nomm lib gul t hx

/-- **The second fact of `+register-fast`** (generated): on the gate with the sample `[clue prod reg]`, the Nock of the pill is `Total.Regs.registerFast`. -/
theorem «s8/register-fast».link (lib : Lib) {ctx : Noun} (hctx : fits store register_fast_context ctx) (clue : Sock) (prod : Sock) (reg : Total.Regs) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hl4 : slot? 2047 ctx = some Pill.layer4) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ r, Total.Regs.registerFast clue prod reg = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C (C clue.toNoun (C prod.toNoun reg.toNoun)) ctx)) formula8 = some (Tone.zero (C (flag r.1) r.2.toNoun)) := by
  link_no_info (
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
  intro r he gul tr; obtain ⟨k, hw⟩ := rfWayT_of he; refine (if hF : False then ?_ else ?_); rotate_left; (focus (rcases rfWayT_split hw with h | h | h | h | h | h | h | h; exact «s8/register-fast@way0».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr; exact «s8/register-fast@way1».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr; exact «s8/register-fast@way2».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr; exact «s8/register-fast@way3».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr; exact «s8/register-fast@way4».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr; exact «s8/register-fast@way5».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr; exact «s8/register-fast@way6».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr; exact «s8/register-fast@way7».link lib hctx clue prod reg r hl1 hl2 hl4 hlib h r rfl gul tr)); intros
  all_goals (try rw [register_fast_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/register-fast/$».nomm, «row9/».nomm, «row12/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula9_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula18, caAll_link, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula11, uniIn_link, formula13, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/register-fast/$».nomm, «row9/».nomm, «row12/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula9_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula18, caAll_link, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula11, uniIn_link, formula13, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := omega) [hcap25, *]) | (link_rw (soPull_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (end_link lib) (first | first | exact Hoon.BiteIs.cell _ _ | exact Or.inr ⟨rfl, rfl⟩ | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/register-template».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, nock_exec, *]; done))) | (link_rw («s8/fast-parent».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s8/register-fast/$/^9».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula18, caAll_link, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula11, uniIn_link, formula13, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit]) <;> try link_simp [«s8/register-fast/$».nomm, «row9/».nomm, «row12/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula9_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula18, caAll_link, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula11, uniIn_link, formula13, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula18, caAll_link, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula11, uniIn_link, formula13, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula18, caAll_link, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula11, uniIn_link, formula13, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula18, caAll_link, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula11, uniIn_link, formula13, hasBy_link, hasByT_link, formula23, cat_link, formula24, gth_link, formula26, formula27, formula28, met_link, formula29, cut_link, formula30, gte_link, formula31, lte_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
