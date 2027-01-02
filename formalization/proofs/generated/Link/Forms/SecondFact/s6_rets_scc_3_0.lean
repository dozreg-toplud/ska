import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_form_cap
import proofs.generated.Link.Forms.SecondFact.s6_form_of
import proofs.generated.Link.Forms.SecondFact.s6_rets_scc_1

/-
Table `Forms`, arm `s6/rets-scc/$/^3/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Forms
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/rets-scc/$/^3/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev rets_scc_step_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, false, true, true, true, true, true] «s6/rets-scc/$/^3/$/^0/$».row.k

theorem rets_scc_step_formula : store.env «s6/rets-scc/$/^3/$/^0/$».row.f = formula19 := bell19_formula

theorem rets_scc_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^3/$/^0/$».row.k x) :
    minkR lib gul t x formula19 = nommG lib gul t x «s6/rets-scc/$/^3/$/^0/$».nomm := rets_scc_step_formula ▸ «s6/rets-scc/$/^3/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+rets-scc`** (generated), in the call form: on its subject with the variables
`m any loc scc cache hb1 hb0 hf0 hf1` any nouns that are their encodings, where the model `retsStepN` returns, the Nock of the pill returns its value. -/
theorem «s6/rets-scc/$/^3/$/^0».link (lib : Lib) {ctx fuelN loc0N memN codeN jetsN callsN jhN : Noun} (callm : FinMap Bell Ring) (m : Bell) (any : Bool) (loc : FinMap Bell ProdForm) (scc : FinMap Bell Unit) (cache : CacheX) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) (hcall : slot? 126 jetsN = some (FinMap.toNoun Ring.toNoun callm)) (hjh : jhN = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) :
    ∀ (rs : Bool × FinMap Bell ProdForm) (x_m x_any x_loc x_scc x_cache x_hb1 x_hb0 x_hf0 x_hf1 : Noun),
      fits store rets_scc_step_context ctx → retsStepN (inlHotF callm) scc cache.rest.inl cache.rest.rets m any loc = some rs →
      x_m = m.toNoun → x_any = (flag any) → x_loc = (FinMap.toNoun ProdForm.toNoun loc) → x_scc = (FinMap.setNoun scc) → x_cache = (SkaModel.Frame.cacheNoun cache) → x_hb1 = (A 1) → x_hb0 = (A 0) → x_hf0 = (A 0) → x_hf1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula19 (C (C x_m (C x_any x_loc)) (C formula21 (C fuelN (C loc0N (C (C formula17 (C (C (C x_hb1 x_hb0) (C x_hf0 x_hf1)) (C memN (C formula22 (C (C x_scc (C (C codeN (C jetsN callsN)) (C jhN x_cache))) ctx))))) (C memN (C formula22 (C (C x_scc (C (C codeN (C jetsN callsN)) (C jhN x_cache))) ctx))))))))) formula19
        = some (Tone.zero (C (flag rs.1) (FinMap.toNoun ProdForm.toNoun rs.2))) := by
  link_no_info (
  intro rs x_m x_any x_loc x_scc x_cache x_hb1 x_hb0 x_hf0 x_hf1 hctx he hx_m hx_any hx_loc hx_scc hx_cache hx_hb1 hx_hb0 hx_hf0 hx_hf1 gul tr; subst hx_m hx_any hx_loc hx_scc hx_cache hx_hb1 hx_hb0 hx_hf0 hx_hf1; unfold retsStepN at he
  all_goals (
    have h_of := fun (nm : Nomm) (r : ProdForm) (h : formOf nm ProdForm.one (Total.tapKeys scc) (Ana.Treap.get loc) (Ana.Treap.get cache.rest.rets) = some r) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula11 (C (C nm.toNoun (C (A 6647407) (C (FinMap.setNoun scc) (C (FinMap.toNoun ProdForm.toNoun loc) (FinMap.toNoun Rets.toNoun cache.rest.rets))))) ctx)) formula11 = some (Tone.zero r.toNoun) from «s6/form-of».link lib (by prove_fits!) nm scc loc cache.rest.rets hl2 hl1 r h gul tr)
    simp only [inlHotF_eq, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he; obtain ⟨nm, hnm, f0, hf0, he⟩ := he; split at he <;> rename_i hcmp <;> cases he
    (try (
      have h_form_cap : ∀ (f : ProdForm) (d : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C f.toNoun (A d)) ctx)) formula3
              = some (Tone.zero (formCap f d).toNoun) :=
          fun f d gul tr => «s6/form-cap».link lib (ctx := ctx) (by prove_fits!) f d (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [formCap] at h_form_cap)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [rets_scc_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-scc/$/^3/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, gutByB_link, gutTop_form, ProdForm.toNoun_inj_iff, putByB_link, formDepth, cacheNoun_rets, cacheNoun_inl, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula25, formula51, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-scc/$/^3/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, gutByB_link, gutTop_form, ProdForm.toNoun_inj_iff, putByB_link, formDepth, cacheNoun_rets, cacheNoun_inl, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula25, formula51, putBy_link, putByT_link, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/form-cap».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw («s6/form-of».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw («s6/rets-scc/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, genNoun_fold, blob_fold]; done))) | (link_rw (gotByB_link lib Nomm.toNoun) (first | assumption | rfl)) | (link_rw (h_of) (first | assumption | rfl)) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, gutByB_link, gutTop_form, ProdForm.toNoun_inj_iff, putByB_link, formDepth, cacheNoun_rets, cacheNoun_inl, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula25, formula51, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s6/rets-scc/$/^3/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, gutByB_link, gutTop_form, ProdForm.toNoun_inj_iff, putByB_link, formDepth, cacheNoun_rets, cacheNoun_inl, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula25, formula51, putBy_link, putByT_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, gutByB_link, gutTop_form, ProdForm.toNoun_inj_iff, putByB_link, formDepth, cacheNoun_rets, cacheNoun_inl, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula25, formula51, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, gutByB_link, gutTop_form, ProdForm.toNoun_inj_iff, putByB_link, formDepth, cacheNoun_rets, cacheNoun_inl, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula25, formula51, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
