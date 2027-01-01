import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_scc_of_hit

/-
Table `Forms`, arm `s6/rets-scc/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/rets-scc/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev rets_scc_kid_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true] «s6/rets-scc/$/^0/$/^0/$».row.k

theorem rets_scc_kid_formula : store.env «s6/rets-scc/$/^0/$/^0/$».row.f = formula15 := bell15_formula

theorem rets_scc_kid_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula15 = nommG lib gul t x «s6/rets-scc/$/^0/$/^0/$».nomm := rets_scc_kid_formula ▸ «s6/rets-scc/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `kid` of `+rets-scc`** (generated), in the call form: on its subject with the variables
`scc c cache` any nouns that are their encodings, where the model `retsKidN` returns, the Nock of the pill returns its value. -/
theorem «s6/rets-scc/$/^0/$/^0».link (lib : Lib) {ctx nN mN c1N memN codeN jetsN callsN heldN jhN c0N : Noun} (rec : FinMap Bell Unit → CacheX → Option CacheX) (scc : FinMap Bell Unit) (c : Bell) (cache : CacheX) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) (hrec : ∀ (s : FinMap Bell Unit) (c1 r1 : CacheX), rec s c1 = some r1 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula22 (C (C (FinMap.setNoun s) (C (C codeN (C jetsN (C callsN heldN))) (C jhN (SkaModel.Frame.cacheNoun c1)))) ctx)) formula22 = some (Tone.zero (SkaModel.Frame.cacheNoun r1))) :
    ∀ (rs : CacheX) (x_scc x_c x_cache : Noun),
      fits store rets_scc_kid_context ctx → retsKidN rec scc c cache = some rs →
      x_scc = (FinMap.setNoun scc) → x_c = c.toNoun → x_cache = (SkaModel.Frame.cacheNoun cache) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula15 (C (C x_c x_cache) (C nN (C formula16 (C (C mN c1N) (C memN (C formula22 (C (C x_scc (C (C codeN (C jetsN (C callsN heldN))) (C jhN c0N))) ctx)))))))) formula15
        = some (Tone.zero (SkaModel.Frame.cacheNoun rs)) := by
  link_no_info (
  intro rs x_scc x_c x_cache hctx he hx_scc hx_c hx_cache gul tr; subst hx_scc hx_c hx_cache; unfold retsKidN at he
  all_goals (
    have h_scc := fun (s : FinMap Bell Unit) (h : Ana.Treap.get cache.sccs c = some s) => «s6/scc-of@hit».link lib (by prove_fits!) cache.sccs callsN c hl2 s h)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [rets_scc_kid_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-scc/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hasInS_link, hasByB_link, cacheNoun_rets, cacheNoun_sccs, cacheNoun_edit_sccs, formula41, hasIn_link, hasInT_link, formula49, hasBy_link, hasByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-scc/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hasInS_link, hasByB_link, cacheNoun_rets, cacheNoun_sccs, cacheNoun_edit_sccs, formula41, hasIn_link, hasInT_link, formula49, hasBy_link, hasByT_link, slotLit] | (link_rw («s6/scc-of@hit».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, genNoun_fold, blob_fold]; done))) | (simp only [rets_cacheNoun_eta]) | (simp only [Option.bind_eq_some_iff] at he; obtain ⟨s1, hs1, hrs1⟩ := he) | (link_rw (h_scc) (first | assumption | rfl)) | (link_rw (hrec) (first | assumption | rfl)) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hasInS_link, hasByB_link, cacheNoun_rets, cacheNoun_sccs, cacheNoun_edit_sccs, formula41, hasIn_link, hasInT_link, formula49, hasBy_link, hasByT_link, slotLit]) <;> try link_simp [«s6/rets-scc/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hasInS_link, hasByB_link, cacheNoun_rets, cacheNoun_sccs, cacheNoun_edit_sccs, formula41, hasIn_link, hasInT_link, formula49, hasBy_link, hasByT_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hasInS_link, hasByB_link, cacheNoun_rets, cacheNoun_sccs, cacheNoun_edit_sccs, formula41, hasIn_link, hasInT_link, formula49, hasBy_link, hasByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hasInS_link, hasByB_link, cacheNoun_rets, cacheNoun_sccs, cacheNoun_edit_sccs, formula41, hasIn_link, hasInT_link, formula49, hasBy_link, hasByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
