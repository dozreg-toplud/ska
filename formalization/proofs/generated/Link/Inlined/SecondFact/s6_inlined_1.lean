import proofs.generated.Link.Inlined.SecondFact.Common
import proofs.generated.Link.Inlined.SecondFact.s6_nomm_size
import proofs.generated.Link.Inlined.SecondFact.s8_safe_fol_fol
import proofs.generated.Link.Inlined.SecondFact.s6_scc_of_hit
import proofs.generated.Link.Inlined.SecondFact.s6_inlined_0

/-
Table `Inlined`, arm `s6/inlined/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inlined
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/inlined/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev inlined_walk_context : Knowledge := Knowledge.slotP store [true, true, false, true, true, true, true, true] «s6/inlined/$/^1/$».row.k

theorem inlined_walk_formula : store.env «s6/inlined/$/^1/$».row.f = formula6 := bell6_formula

theorem inlined_walk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inlined/$/^1/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s6/inlined/$/^1/$».nomm := inlined_walk_formula ▸ «s6/inlined/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `walk` of `+inlined`** (generated), in the call form: on its subject with the variables
`nomm cache hb1 hb0 hf0 hf1` any nouns that are their encodings, where the model `inlWalkN` returns, the Nock of the pill returns its value. -/
theorem «s6/inlined/$/^1».link (lib : Lib) {ctx nN bN codeN jetsN callsN jhN c0N : Noun} {ν : Type} (cm : FinMap Bell ν) (cf : ν → FinMap Bell Unit) (callm : FinMap Bell Noun) (rec : Bell → CacheX → Option (Nomm × CacheX)) (nomm : Nomm) (cache : CacheX) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) (hcall : slot? 126 jetsN = some (FinMap.toNoun (fun x => x) callm)) (hjh : jhN = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) (hcalls : callsN = FinMap.toNoun (fun e => FinMap.setNoun (cf e)) cm) (hrec : ∀ (cb : Bell) (c1 : CacheX) (r1 : Nomm × CacheX), rec cb c1 = some r1 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C cb.toNoun (C (C codeN (C jetsN callsN)) (C jhN (Frame.cacheNoun c1)))) ctx)) formula7 = some (Tone.zero (C r1.1.toNoun (Frame.cacheNoun r1.2)))) :
    ∀ (rs : Nomm × CacheX) (x_nomm x_cache x_hb1 x_hb0 x_hf0 x_hf1 : Noun),
      fits store inlined_walk_context ctx → inlWalkN (fun _ => false) (inlCallsF cm cf) rec nomm cache = some rs →
      x_nomm = nomm.toNoun → x_cache = (SkaModel.Frame.cacheNoun cache) → x_hb1 = (A 1) → x_hb0 = (A 0) → x_hf0 = (A 0) → x_hf1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C x_nomm (C (C formula5 (C (C (C x_hb1 x_hb0) (C x_hf0 x_hf1)) (C nN (C formula7 (C (C bN (C (C codeN (C jetsN callsN)) (C jhN c0N))) ctx))))) (C nN (C formula7 (C (C bN (C (C codeN (C jetsN callsN)) (C jhN x_cache))) ctx)))))) formula6
        = some (Tone.zero (C rs.1.toNoun (SkaModel.Frame.cacheNoun rs.2))) := by
  link_no_info (
  fun_induction inlWalkN (fun _ => false) (inlCallsF cm cf) rec nomm cache <;> intro rs x_nomm x_cache x_hb1 x_hb0 x_hf0 x_hf1 hctx he hx_nomm hx_cache hx_hb1 hx_hb0 hx_hf0 hx_hf1 gul tr <;> subst hx_nomm hx_cache hx_hb1 hx_hb0 hx_hf0 hx_hf1
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    try (simp only [inl_forall_nomm_const] at *)
    (try (
      have h_nomm_size : ∀ (nomm : Nomm) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C nomm.toNoun ctx)) formula1
              = some (Tone.zero (A (Total.nommSizeGo nomm 0))) :=
          fun nomm gul tr => «s6/nomm-size».link lib (ctx := ctx) (by prove_fits!) nomm (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      skip))
    (try (
      have h_safe_fol_fol : ∀ (nomm : Nomm) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C nomm.toNoun ctx)) formula3
              = some (Tone.zero (flag (safeFolFol nomm))) :=
          fun nomm gul tr => «s8/safe-fol-fol».link lib (ctx := ctx) (by prove_fits!) nomm  gul tr
      (try simp only [hintSafeMemo, hintSafe, stopTag, Tag.memo] at h_safe_fol_fol)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [inlined_walk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inlined/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, inlGut_set, inlCalls_has, inlCalls_mem, Total.nommSize, getByB_link, gutByB_link, hasInB_link, unitNoun_link_none, unitNoun_link_some, inl_cacheNoun_eta, Total.inlineMax, formula8, gth_link, formula16, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula17, hasIn_link, hasInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/inlined/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, inlGut_set, inlCalls_has, inlCalls_mem, Total.nommSize, getByB_link, gutByB_link, hasInB_link, unitNoun_link_none, unitNoun_link_some, inl_cacheNoun_eta, Total.inlineMax, formula8, gth_link, formula16, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula17, hasIn_link, hasInT_link, slotLit] | (link_rw («s6/nomm-size».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, nock_exec, *]; done))) | (link_rw («s8/safe-fol-fol».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, nock_exec, *]; done))) | (link_rw («s6/scc-of@hit».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rw («s6/inlined/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, genNoun_fold, blob_fold]; done))) | (simp only [inl_forall_nomm_const] at *) | (inl_one <;> (try (link_settle link_case [Option.bind_eq_some_iff, Option.map_eq_some_iff]))) | (link_test [Option.bind_eq_some_iff, Option.map_eq_some_iff]) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, inlGut_set, inlCalls_has, inlCalls_mem, Total.nommSize, getByB_link, gutByB_link, hasInB_link, unitNoun_link_none, unitNoun_link_some, inl_cacheNoun_eta, Total.inlineMax, formula8, gth_link, formula16, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula17, hasIn_link, hasInT_link, slotLit]) <;> try link_simp [«s6/inlined/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, inlGut_set, inlCalls_has, inlCalls_mem, Total.nommSize, getByB_link, gutByB_link, hasInB_link, unitNoun_link_none, unitNoun_link_some, inl_cacheNoun_eta, Total.inlineMax, formula8, gth_link, formula16, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula17, hasIn_link, hasInT_link, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, inlGut_set, inlCalls_has, inlCalls_mem, Total.nommSize, getByB_link, gutByB_link, hasInB_link, unitNoun_link_none, unitNoun_link_some, inl_cacheNoun_eta, Total.inlineMax, formula8, gth_link, formula16, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula17, hasIn_link, hasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, inlHotF_eq, inlGut_set, inlCalls_has, inlCalls_mem, Total.nommSize, getByB_link, gutByB_link, hasInB_link, unitNoun_link_none, unitNoun_link_some, inl_cacheNoun_eta, Total.inlineMax, formula8, gth_link, formula16, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula17, hasIn_link, hasInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Inlined
end Link
end Formalization
