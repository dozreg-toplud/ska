import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_code_pass
import proofs.generated.Link.Ev.SecondFact.s8_ev_code

/-
Table `Ev`, arm `s8/ev/real/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ev/real/$` knows of the context of its gate. -/
noncomputable abbrev real_context : Knowledge := Knowledge.slotP store [true, true] «s8/ev/real/$».row.k

theorem real_formula : store.env «s8/ev/real/$».row.f = formula20 := bell20_formula

theorem real_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/real/$».row.k x) :
    minkR lib gul t x formula20 = nommG lib gul t x «s8/ev/real/$».nomm := real_formula ▸ «s8/ev/real/$».runs_nomm lib gul t hx

/-- **The second fact of `+real`** (generated): on the gate with the sample `[v st cod]`, the Nock of the pill is `Ana.EvDoor.real`. -/
theorem «s8/ev/real».link (lib : Lib) {ctx : Noun} (hctx : fits store real_context ctx) (D : Ana.EvDoor) (reg : Total.Regs) (v : EvVal) (st : Ana.EvSt FinMap) (cod : Bool) (fl : Noun) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (hsta : StaNo D) (hsrc : slot? 222 ctx = some D.src) (hv : v.NoAx0) (hfl : fl = flag cod) :
    ∀ r, D.real v st cod = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula20 (C (C v.toNoun (C st.toNoun fl)) ctx)) formula20 = some (Tone.zero (r.toNoun id)) := by
  link_no_info (
  fun_induction D.real v st cod <;> intros
  all_goals (try simp only [link_flag_true, link_flag_false] at *)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [real_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/real/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, formula55, formula56, formula63, caAll_link, formula64, formula65, formula66, caUni_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/real/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, formula55, formula56, formula63, caAll_link, formula64, formula65, formula66, caUni_link, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (piSlot_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw (soPull_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (dec_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw (caPat_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/code@pass».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (simp only [link_flag_true, link_flag_false] at *) | ev_open | ev_test | (rename (EvVal.NoAx0 (EvVal.pair _ _)) => hv_; obtain ⟨hv1_, hv2_⟩ := hv_) | ev_next | (link_rw (caPat_yes_link lib) (assumption)) | (link_rw («s8/ev/code».link lib (D := D) (reg := reg)) (first | assumption | prove_fits! | (simp [nock_exec, *]; done))) | ev_bool | (link_peek <;> (try link_norm [EvVal.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, formula55, formula56, formula63, caAll_link, formula64, formula65, formula66, caUni_link, slotLit]) <;> try link_simp [«s8/ev/real/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, formula55, formula56, formula63, caAll_link, formula64, formula65, formula66, caUni_link, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [EvVal.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, formula55, formula56, formula63, caAll_link, formula64, formula65, formula66, caUni_link, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [EvVal.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, formula55, formula56, formula63, caAll_link, formula64, formula65, formula66, caUni_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [EvVal.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, formula55, formula56, formula63, caAll_link, formula64, formula65, formula66, caUni_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
