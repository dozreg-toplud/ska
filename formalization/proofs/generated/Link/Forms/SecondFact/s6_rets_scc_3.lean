import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_rets_scc_3_1
import proofs.generated.Link.Forms.SecondFact.s6_rets_scc_3_0

/-
Table `Forms`, arm `s6/rets-scc/$/^3/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/rets-scc/$/^3/$` knows of the context of its gate. -/
noncomputable abbrev rets_scc_fuel_context : Knowledge := Knowledge.slotP store [true, true, true, false, true, true, true, true, true] «s6/rets-scc/$/^3/$».row.k

theorem rets_scc_fuel_formula : store.env «s6/rets-scc/$/^3/$».row.f = formula21 := bell21_formula

theorem rets_scc_fuel_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^3/$».row.k x) :
    minkR lib gul t x formula21 = nommG lib gul t x «s6/rets-scc/$/^3/$».nomm := rets_scc_fuel_formula ▸ «s6/rets-scc/$/^3/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `fuel` of `+rets-scc`** (generated), in the call form: on its subject with the variables
`scc mem cache fuel loc hb1 hb0 hf0 hf1` any nouns that are their encodings, where the model `retsTrapN` returns, the Nock of the pill returns its value. -/
theorem «s6/rets-scc/$/^3».link (lib : Lib) {ctx codeN jetsN callsN jhN : Noun} (callm : FinMap Bell Ring) (scc : FinMap Bell Unit) (mem : List Bell) (cache : CacheX) (fuel : Nat) (loc : FinMap Bell ProdForm) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) (hcall : slot? 126 jetsN = some (FinMap.toNoun Ring.toNoun callm)) (hjh : jhN = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) :
    ∀ (rs : CacheX) (x_scc x_mem x_cache x_fuel x_loc x_hb1 x_hb0 x_hf0 x_hf1 : Noun),
      fits store rets_scc_fuel_context ctx → retsTrapN (inlHotF callm) scc mem cache fuel loc = some rs →
      x_scc = (FinMap.setNoun scc) → x_mem = (listNoun Bell.toNoun mem) → x_cache = (SkaModel.Frame.cacheNoun cache) → x_fuel = (A fuel) → x_loc = (FinMap.toNoun ProdForm.toNoun loc) → x_hb1 = (A 1) → x_hb0 = (A 0) → x_hf0 = (A 0) → x_hf1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C x_fuel (C x_loc (C (C formula17 (C (C (C x_hb1 x_hb0) (C x_hf0 x_hf1)) (C x_mem (C formula22 (C (C x_scc (C (C codeN (C jetsN callsN)) (C jhN x_cache))) ctx))))) (C x_mem (C formula22 (C (C x_scc (C (C codeN (C jetsN callsN)) (C jhN x_cache))) ctx))))))) formula21
        = some (Tone.zero (SkaModel.Frame.cacheNoun rs)) := by
  link_no_info (
  fun_induction retsTrapN (inlHotF callm) scc mem cache fuel loc <;> intro rs x_scc x_mem x_cache x_fuel x_loc x_hb1 x_hb0 x_hf0 x_hf1 hctx he hx_scc hx_mem hx_cache hx_fuel hx_loc hx_hb1 hx_hb0 hx_hf0 hx_hf1 gul tr <;> subst hx_scc hx_mem hx_cache hx_fuel hx_loc hx_hb1 hx_hb0 hx_hf0 hx_hf1
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    have h_bell := fun (y : Noun) (hy : slot? 31 ctx = some y) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C Pill.ident_mold.battery (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) y)) formula26 = some (Tone.zero (C (C (A 1) (A 0)) (C (A 0) (A 0)))) from bellBunt_ctx lib hy (slot_of_fits (mkStore_ok _) hctx 2039 sockArm (by rfl) (by kernel_rfl)) (slot_of_fits (mkStore_ok _) hctx 2038 capeArm (by rfl) (by kernel_rfl)) gul tr)
    simp only [retsRoundN, Option.map_eq_some_iff, Option.bind_eq_some_iff] at he; obtain ⟨⟨any, L⟩, hrd, he⟩ := he; cases any <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he <;> (try subst he))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [rets_scc_fuel_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-scc/$/^3/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, retsEndN, cacheNoun_rets, cacheNoun_edit_rets, formula29, formula28, formula30, formula31, gasBy_link, gasByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-scc/$/^3/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, retsEndN, cacheNoun_rets, cacheNoun_edit_rets, formula29, formula28, formula30, formula31, gasBy_link, gasByT_link, slotLit] | (link_rw (dec_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, genNoun_fold, blob_fold]; done))) | (show _ = SkaModel.Frame.cacheNoun (setRets cache _); rfl) | (link_rw (h_bell) (first | assumption | rfl)) | (link_rw (roll_link lib (pn := fun p : Bell => p.toNoun) (toN := fun s : Bool × FinMap Bell ProdForm => C (flag s.1) (FinMap.toNoun ProdForm.toNoun s.2)) (gf := fun p s => retsStepN (inlHotF callm) scc cache.rest.inl cache.rest.rets p s.1 s.2) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s2 hi h gul tr; exact «s6/rets-scc/$/^3/$/^0».link lib callm p s.1 s.2 scc cache hl1 hl2 hcall rfl s2 _ _ _ _ _ _ _ _ _ (by prove_fits!) h rfl rfl rfl rfl rfl rfl rfl rfl rfl gul tr))) | (link_rw (turnT_link lib (pn := fun p : Bell => p.toNoun) (pb := fun y : Bell × Rets => C y.1.toNoun y.2.toNoun) (F := retsOneN L)) (first | assumption | rfl | (intro p hp gul tr; exact «s6/rets-scc/$/^3/$/^1».link lib p L hl1 hl2 _ _ _ _ _ _ (by prove_fits!) rfl (by first | rfl | exact (FinMap.toNoun_empty _).symm) rfl rfl rfl rfl gul tr))) | (link_rw (turnT_link lib (pn := fun p : Bell => p.toNoun) (pb := fun y : Bell × Rets => C y.1.toNoun y.2.toNoun) (F := retsOneN (Ana.Treap.empty : FinMap Bell ProdForm))) (first | assumption | rfl | (intro p hp gul tr; exact «s6/rets-scc/$/^3/$/^1».link lib p (Ana.Treap.empty : FinMap Bell ProdForm) hl1 hl2 _ _ _ _ _ _ (by prove_fits!) rfl (by first | rfl | exact (FinMap.toNoun_empty _).symm) rfl rfl rfl rfl gul tr))) | (link_rw (gasByB_link lib Rets.toNoun) (first | assumption | rfl)) | (link_peek <;> (try link_norm [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, retsEndN, cacheNoun_rets, cacheNoun_edit_rets, formula29, formula28, formula30, formula31, gasBy_link, gasByT_link, slotLit]) <;> try link_simp [«s6/rets-scc/$/^3/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, retsEndN, cacheNoun_rets, cacheNoun_edit_rets, formula29, formula28, formula30, formula31, gasBy_link, gasByT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, retsEndN, cacheNoun_rets, cacheNoun_edit_rets, formula29, formula28, formula30, formula31, gasBy_link, gasByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, retsEndN, cacheNoun_rets, cacheNoun_edit_rets, formula29, formula28, formula30, formula31, gasBy_link, gasByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
