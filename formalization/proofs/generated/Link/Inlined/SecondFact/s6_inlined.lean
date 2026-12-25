import proofs.generated.Link.Inlined.SecondFact.Common
import proofs.generated.Link.Inlined.SecondFact.s6_inlined_1

/-
Table `Inlined`, arm `s6/inlined/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/inlined/$` knows of the context of its gate. -/
noncomputable abbrev inlined_context : Knowledge := Knowledge.slotP store [true, true] «s6/inlined/$».row.k

theorem inlined_formula : store.env «s6/inlined/$».row.f = formula7 := bell7_formula

theorem inlined_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inlined/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s6/inlined/$».nomm := inlined_formula ▸ «s6/inlined/$».runs_nomm lib gul t hx

/-- **The second fact of `+inlined`** (generated): on the gate with the sample `[b long_ska jets_hot cache]`, the Nock of the pill is `inlinedStep`. -/
theorem «s6/inlined».link (lib : Lib) {ctx : Noun} (hctx : fits store inlined_context ctx) {jetsN jhN : Noun} (L : Bake.LongB FinMap) (fl : FinMap Bell (Bool × Bool)) (callm : FinMap Bell Noun) (rec : Bell → CacheX → Option (Nomm × CacheX)) (b : Bell) (c : CacheX) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) (hcall : slot? 126 jetsN = some (FinMap.toNoun (fun x => x) callm)) (hjh : jhN = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) (hrec : ∀ (cb : Bell) (c1 : CacheX) (r1 : Nomm × CacheX), rec cb c1 = some r1 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C cb.toNoun (C (C (Frame.codeNoun fl L.code) (C jetsN (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code))) (C jhN (Frame.cacheNoun c1)))) ctx)) formula7 = some (Tone.zero (C r1.1.toNoun (Frame.cacheNoun r1.2)))) :
    ∀ r, inlinedStep (Bake.realOf L.code) (fun _ => false) (inlCallsF L.code (fun e => e.calls)) rec b c = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C b.toNoun (C (C (Frame.codeNoun fl L.code) (C jetsN (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code))) (C jhN (Frame.cacheNoun c)))) ctx)) formula7 = some (Tone.zero (C (r).1.toNoun (SkaModel.Frame.cacheNoun (r).2))) := by
  link_no_info (
  unfold inlinedStep; intro r he gul tr; cases hg : Ana.Treap.get c.rest.inl b <;> simp only [hg, Bake.realOf, Option.some.injEq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he <;> (try subst he); intros
  all_goals (try rw [inlined_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inlined/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hg, setInl, getByB_link, putByB_link, unitNoun_link_none, unitNoun_link_some, formula9, getBy_link, getByT_link, formula14, formula18, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/inlined/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hg, setInl, getByB_link, putByB_link, unitNoun_link_none, unitNoun_link_some, formula9, getBy_link, getByT_link, formula14, formula18, putBy_link, putByT_link, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/inlined/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, cacheNoun_mk, cacheNoun_wut, nock_exec, *]; done))) | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (inl_gotCode_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hg, setInl, getByB_link, putByB_link, unitNoun_link_none, unitNoun_link_some, formula9, getBy_link, getByT_link, formula14, formula18, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s6/inlined/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hg, setInl, getByB_link, putByB_link, unitNoun_link_none, unitNoun_link_some, formula9, getBy_link, getByT_link, formula14, formula18, putBy_link, putByT_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hg, setInl, getByB_link, putByB_link, unitNoun_link_none, unitNoun_link_some, formula9, getBy_link, getByT_link, formula14, formula18, putBy_link, putByT_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hg, setInl, getByB_link, putByB_link, unitNoun_link_none, unitNoun_link_some, formula9, getBy_link, getByT_link, formula14, formula18, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cacheNoun_mk, cacheNoun_wut, hg, setInl, getByB_link, putByB_link, unitNoun_link_none, unitNoun_link_some, formula9, getBy_link, getByT_link, formula14, formula18, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s6/inlined/$/^1/$ s6/inlined/$

end Gen.Inlined
end Link
end Formalization
