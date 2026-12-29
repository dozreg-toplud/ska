import proofs.generated.Link.LocalSure.SecondFact.Common
import proofs.generated.Link.LocalSure.SecondFact.s6_look_ord
import proofs.generated.Link.LocalSure.SecondFact.s6_axe_in_less_cape

/-
Table `LocalSure`, arm `s6/inter1-to-inter2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.LocalSure
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/inter1-to-inter2/$` knows of the context of its gate. -/
noncomputable abbrev inter1_to_inter2_context : Knowledge := Knowledge.slotP store [true, true] «s6/inter1-to-inter2/$».row.k

theorem inter1_to_inter2_formula : store.env «s6/inter1-to-inter2/$».row.f = formula8 := bell8_formula

theorem inter1_to_inter2_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter1-to-inter2/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s6/inter1-to-inter2/$».nomm := inter1_to_inter2_formula ▸ «s6/inter1-to-inter2/$».runs_nomm lib gul t hx

/-- **The second fact of `+inter1-to-inter2`** (generated): on the gate with the sample `[intr less]`, the Nock of the pill is `i12`. -/
theorem «s6/inter1-to-inter2».link (lib : Lib) {ctx : Noun} (hctx : fits store inter1_to_inter2_context ctx) (ned : NeedOrd) (lok : S) (less : Cape) (hl2 : slot? 65535 ctx = some Pill.layer2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, i12 less (I1.mk ned lok []) = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C (C (inter1Noun (I1.mk ned lok [])) less.toNoun) ctx)) formula8 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have h_look := fun (ned : NeedOrd) (lok : S) (r : NeedOrd) (gul : Noun) (tr : Trace) (he : lookOrd ned lok = some r) => «s6/look-ord».link lib (ctx := ctx) (by prove_fits) (⟨ned, lok⟩ : SureO S) hl2 hl1 r he gul tr
  simp only [sureONoun_mk] at h_look
  obtain ⟨af, haf⟩ : ∃ af : Noun, af = store.env «s6/axe-in-less-cape/$».row.f := ⟨_, rfl⟩
  have h_ax : ∀ (x : Nat), x ≠ 0 → ∀ (s u gul : Noun) (tr : Trace), minkR lib gul tr (C (C (A 8) (C (C (A 9) (C (A Pill.armtab.«s6/axe-in-less-cape».cax) (C (A 0) (A 31)))) Pill.nhbb4dccd22cce)) (C (A x) (C s (C (C u less.toNoun) ctx)))) (C (A 8) (C (C (A 9) (C (A Pill.armtab.«s6/axe-in-less-cape».cax) (C (A 0) (A 31)))) Pill.nhbb4dccd22cce)) = some (Tone.zero (flag (axeInCape x less))) := by
    intro x hx s u gul tr
    have hz := slot_of_fits (mkStore_ok _) hctx Pill.armtab.«s6/axe-in-less-cape».cax (C (A 8) (C (C (A 1) (C (A 0) (A 1))) (C (C (A 1) af) (C (A 0) (A 1))))) (by rfl) (by rw [haf]; kernel_rfl)
    have h : nock (C af (C (C (A x) less.toNoun) ctx)) af = some (flag (axeInCape x less)) := by rw [haf, axe_in_less_cape_formula]; exact nock_of_minkR («s6/axe-in-less-cape».link lib (ctx := ctx) (by prove_fits) x less hl1 (axeInCape x less) (by simp only [axeInLessCape, ite_eq_right hx]) (A 0) [])
    exact minkR_of_nock lib gul tr (less_gate (core := ctx) (t := C (A 0) (A 1)) (by simp [nock_exec]) hz (by simp [nock_exec]) h)
  unfold Pill.armtab.«s6/axe-in-less-cape».cax at h_ax
  intro r he gul tr; simp only [i12, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he; obtain ⟨l, h1, s, h2, f, h3, rfl⟩ := he; obtain ⟨rfl, hnz⟩ := lokLess_tap h1; obtain ⟨hf, hm⟩ := i12Forks_eq h3; have a := fun gul tr => h_look ned _ s gul tr h2; have h_gate := fun x hx => h_ax x (hnz x hx); have h_turn : ∀ bp bs bc, minkR lib gul tr (C Pill.turn.battery (C (C (A 0) (C bp (C bs bc))) Pill.layer2)) Pill.turn.battery = some (Tone.zero (A 0)) := fun bp bs bc => turn_link lib A A [] bp bs bc gul tr (by simp); clear h1 h2 h3 hm h_look h_ax; intros
  all_goals (try rw [inter1_to_inter2_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inter1-to-inter2/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, h_turn, silt_cs_ls, I2.toNoun, inter1Forks_list, formula12, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula15, formula16, silt_link, siltT_link, silt_cs_ls, formula17, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/inter1-to-inter2/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, h_turn, silt_cs_ls, I2.toNoun, inter1Forks_list, formula12, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula15, formula16, silt_link, siltT_link, silt_cs_ls, formula17, slotLit] | (link_rw (skip_link lib) (first | first | rfl | assumption | intro x hx gul tr; exact h_gate x hx _ _ gul tr | assumption | (simp [nock_exec, *]; done))) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/look-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, h_turn, silt_cs_ls, I2.toNoun, inter1Forks_list, formula12, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula15, formula16, silt_link, siltT_link, silt_cs_ls, formula17, slotLit]) <;> try link_simp [«s6/inter1-to-inter2/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, h_turn, silt_cs_ls, I2.toNoun, inter1Forks_list, formula12, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula15, formula16, silt_link, siltT_link, silt_cs_ls, formula17, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, h_turn, silt_cs_ls, I2.toNoun, inter1Forks_list, formula12, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula15, formula16, silt_link, siltT_link, silt_cs_ls, formula17, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, h_turn, silt_cs_ls, I2.toNoun, inter1Forks_list, formula12, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula15, formula16, silt_link, siltT_link, silt_cs_ls, formula17, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, h_turn, silt_cs_ls, I2.toNoun, inter1Forks_list, formula12, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula15, formula16, silt_link, siltT_link, silt_cs_ls, formula17, slotLit]))
  all_goals (try grind)
  )

end Gen.LocalSure
end Link
end Formalization
