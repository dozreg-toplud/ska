import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_nomm_callees
import proofs.generated.Link.Forms.SecondFact.s6_rets_scc_0_0

/-
Table `Forms`, arm `s6/rets-scc/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/rets-scc/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev rets_scc_mem_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/rets-scc/$/^0/$».row.k

theorem rets_scc_mem_formula : store.env «s6/rets-scc/$/^0/$».row.f = formula16 := bell16_formula

theorem rets_scc_mem_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^0/$».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «s6/rets-scc/$/^0/$».nomm := rets_scc_mem_formula ▸ «s6/rets-scc/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `mem` of `+rets-scc`** (generated), in the call form: on its subject with the variables
`scc m cache` any nouns that are their encodings, where the model `retsMemN` returns, the Nock of the pill returns its value. -/
theorem «s6/rets-scc/$/^0».link (lib : Lib) {ctx memN codeN jetsN callsN heldN jhN c0N : Noun} (inl : Bell → CacheX → Option (Nomm × CacheX)) (code : FinMap Bell (Bake.VarEntry FinMap)) (kids : Nomm → Nomm → FinMap Bell Unit) (rec : FinMap Bell Unit → CacheX → Option CacheX) (scc : FinMap Bell Unit) (m : Bell) (cache : CacheX) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) (hcode : codeN = SkaModel.Frame.codeNoun code) (hkids : ∀ (n nm : Nomm) (k : Bell), Ana.Treap.has (kids n nm) k = (Ana.Treap.has (nommCalleesS n) k || Ana.Treap.has (nommCalleesS nm) k)) (hrec : ∀ (s : FinMap Bell Unit) (c1 r1 : CacheX), rec s c1 = some r1 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula22 (C (C (FinMap.setNoun s) (C (C codeN (C jetsN (C callsN heldN))) (C jhN (SkaModel.Frame.cacheNoun c1)))) ctx)) formula22 = some (Tone.zero (SkaModel.Frame.cacheNoun r1))) (hinl : ∀ (b : Bell) (c1 : CacheX) (r1 : Nomm × CacheX), inl b c1 = some r1 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula27 (C (C b.toNoun (C (C codeN (C jetsN (C callsN heldN))) (C jhN (SkaModel.Frame.cacheNoun c1)))) ctx)) formula27 = some (Tone.zero (C r1.1.toNoun (SkaModel.Frame.cacheNoun r1.2)))) :
    ∀ (rs : CacheX) (x_scc x_m x_cache : Noun),
      fits store rets_scc_mem_context ctx → retsMemN inl (Bake.realOf code) kids rec scc m cache = some rs →
      x_scc = (FinMap.setNoun scc) → x_m = m.toNoun → x_cache = (SkaModel.Frame.cacheNoun cache) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (C x_m x_cache) (C memN (C formula22 (C (C x_scc (C (C codeN (C jetsN (C callsN heldN))) (C jhN c0N))) ctx))))) formula16
        = some (Tone.zero (SkaModel.Frame.cacheNoun rs)) := by
  link_no_info (
  intro rs x_scc x_m x_cache hctx he hx_scc hx_m hx_cache gul tr; subst hx_scc hx_m hx_cache; unfold retsMemN at he
  all_goals (
    have h_bell := fun (y : Noun) (hy : slot? 31 ctx = some y) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C Pill.ident_mold.battery (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) y)) formula26 = some (Tone.zero (C (C (A 1) (A 0)) (C (A 0) (A 0)))) from bellBunt_ctx lib hy (slot_of_fits (mkStore_ok _) hctx 2039 sockArm (by rfl) (by kernel_rfl)) (slot_of_fits (mkStore_ok _) hctx 2038 capeArm (by rfl) (by kernel_rfl)) gul tr)
    subst hcode; simp only [Bake.realOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he; obtain ⟨r1, hr1, nomm, ⟨e, hent, hnomm⟩, hrep⟩ := he; subst hnomm; have h_inl := hinl m cache r1 hr1; have h_uni := fun gul tr => uniInS_link lib (nommCalleesS r1.1) (nommCalleesS e.nomm) (kids r1.1 e.nomm) gul tr (hkids r1.1 e.nomm)
    (try (
      have h_nomm_callees : ∀ (nomm : Nomm) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C nomm.toNoun ctx)) formula13
              = some (Tone.zero (FinMap.setNoun (nommCalleesS nomm))) :=
          fun nomm gul tr => «s6/nomm-callees».link lib (ctx := ctx) (by prove_fits!) nomm (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [rets_scc_mem_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-scc/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, formula25, formula23, formula24, uniIn_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-scc/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, formula25, formula23, formula24, uniIn_link, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/nomm-callees».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, genNoun_fold, blob_fold]; done))) | (link_rw (h_bell) (first | assumption | rfl)) | (link_rw (h_inl) (first | assumption | rfl)) | (link_rw (h_uni) (first | assumption | rfl)) | (link_rw (retsGotCode_link lib) (first | assumption | rfl)) | (link_rw (repIn_link lib (κ := Bell) (toN := fun s : CacheX => SkaModel.Frame.cacheNoun s) (gf := fun p s => retsKidN rec scc p.1 s) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s2 hi h gul tr; exact «s6/rets-scc/$/^0/$/^0».link lib rec scc p.1 s hl1 hl2 hrec s2 _ _ _ (by prove_fits!) h rfl rfl rfl gul tr))) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, formula25, formula23, formula24, uniIn_link, slotLit]) <;> try link_simp [«s6/rets-scc/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, formula25, formula23, formula24, uniIn_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, formula25, formula23, formula24, uniIn_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, formula25, formula23, formula24, uniIn_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
