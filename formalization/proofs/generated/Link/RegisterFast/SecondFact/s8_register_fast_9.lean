import proofs.generated.Link.RegisterFast.SecondFact.Common
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_fast_9_1

/-
Table `RegisterFast`, arm `s8/register-fast/$/^9/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/register-fast/$/^9/$` knows of the context of its gate. -/
noncomputable abbrev register_fast_past_loop_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true] «s8/register-fast/$/^9/$».row.k

theorem register_fast_past_loop_formula : store.env «s8/register-fast/$/^9/$».row.f = formula7 := bell7_formula

theorem register_fast_past_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-fast/$/^9/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s8/register-fast/$/^9/$».nomm := register_fast_past_loop_formula ▸ «s8/register-fast/$/^9/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `past-loop` of `+register-fast`** (generated), in the call form: on its subject with the variables
`past fore battD axis label cl reg` any nouns that are their encodings, where the model `rfPastT` returns, the Nock of the pill returns its value. -/
theorem «s8/register-fast/$/^9».link (lib : Lib) {ctx bc par mis smp : Noun} (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Total.Regs) (past : List Total.Pax) (hmis : mis = A 1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ (rs : Bool × Total.Regs) (x_past x_fore x_battD x_axis x_label x_cl x_reg : Noun),
      fits store register_fast_past_loop_context ctx → rfPastT label fore battD axis cl reg past = some rs →
      x_past = (listNoun Total.Pax.toNoun past) → x_fore = fore.toNoun → x_battD = battD → x_axis = (A axis) → x_label = (A label) → x_cl = cl → x_reg = reg.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C x_past (C x_fore (C (C bc x_battD) (C x_axis (C par (C x_label (C x_cl (C (C mis x_reg) (C formula8 (C smp ctx))))))))))) formula7
        = some (Tone.zero (C (flag rs.1) rs.2.toNoun)) := by
  link_no_info (
  fun_induction rfPastT label fore battD axis cl reg past <;> intro rs x_past x_fore x_battD x_axis x_label x_cl x_reg hctx he hx_past hx_fore hx_battD hx_axis hx_label hx_cl hx_reg gul tr <;> subst hx_past hx_fore hx_battD hx_axis hx_label hx_cl hx_reg
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    subst hmis
    obtain ⟨psc, hpsc, hdps⟩ := slot_some_of_fits (mkStore_ok _) (ax := 1019) (by rfl) (by rfl) hctx
    obtain ⟨psf, hpsf, hdpf⟩ := slot_some_of_fits (mkStore_ok _) (ax := 508) (by rfl) (by rfl) hctx
    have hfe : psf = formula12 := Eq.trans hdpf (by kernel_rfl)
    subst hfe
    obtain ⟨pss, hps⟩ := gate254 hpsf hpsc
    have hf3 := formula3_fold
    simp only [formula2_fold] at hf3)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [register_fast_past_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/register-fast/$/^9/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, id, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/register-fast/$/^9/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, id, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit] | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/register-fast/$/^9/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, genNoun_fold, blob_fold]; done))) | (link_rw (rfGetJu_link lib) (first | assumption)) | (link_rw (rfTap_link lib) (first | exact rfTap_list ‹tapL _ _ = some _›)) | (rename_i hz; refine («s8/register-fast/$/^9/$/^1».link lib _ _ _ _ _ _ _ _ _ rfl hl2 hlib ?_ _ _ _ _ _ _ _ _ _ (by prove_fits!) he rfl rfl rfl rfl rfl rfl rfl rfl gul tr).trans ?_; (rintro ⟨_ | _, b⟩ hb gul tr <;> first | exact hz.1 b _ _ _ _ _ _ _ hb rfl rfl rfl rfl rfl rfl rfl gul tr | exact hz.2 b _ _ _ _ _ _ _ hb rfl rfl rfl rfl rfl rfl rfl gul tr | exact hz _ _ _ _ _ _ _ _ hctx hb rfl rfl rfl rfl rfl rfl rfl gul tr); (first | rfl | (simp [*, flag]; done))) | (rename_i hz _; refine («s8/register-fast/$/^9/$/^1».link lib _ _ _ _ _ _ _ _ _ rfl hl2 hlib ?_ _ _ _ _ _ _ _ _ _ (by prove_fits!) he rfl rfl rfl rfl rfl rfl rfl rfl gul tr).trans ?_; (rintro ⟨_ | _, b⟩ hb gul tr <;> first | exact hz.1 b _ _ _ _ _ _ _ hb rfl rfl rfl rfl rfl rfl rfl gul tr | exact hz.2 b _ _ _ _ _ _ _ hb rfl rfl rfl rfl rfl rfl rfl gul tr | exact hz _ _ _ _ _ _ _ _ hctx hb rfl rfl rfl rfl rfl rfl rfl gul tr); (first | rfl | (simp [*, flag]; done))) | (link_peek <;> (try link_norm [listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, id, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit]) <;> try link_simp [«s8/register-fast/$/^9/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, id, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, id, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Total.Pax.toNoun_mk, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, id, formula9, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula21, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
