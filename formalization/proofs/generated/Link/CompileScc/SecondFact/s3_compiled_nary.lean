import proofs.generated.Link.CompileScc.SecondFact.Common

/-
Table `CompileScc`, arm `s3/compiled-nary/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CompileScc
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s3/compiled-nary/$` knows of the context of its gate. -/
noncomputable abbrev compiled_nary_context : Knowledge := Knowledge.slotP store [true, true] «s3/compiled-nary/$».row.k

theorem compiled_nary_formula : store.env «s3/compiled-nary/$».row.f = formula6 := bell6_formula

theorem compiled_nary_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compiled-nary/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s3/compiled-nary/$».nomm := compiled_nary_formula ▸ «s3/compiled-nary/$».runs_nomm lib gul t hx

/-- **The second fact of `+compiled-nary`** (generated): on the gate with the sample `[b scc]`, the Nock of the pill is `compiledNaryM`. -/
theorem «s3/compiled-nary».link (lib : Lib) {ctx : Noun} (hctx : fits store compiled_nary_context ctx) (c cT : CacheX) (m : FinMap Bell (Straight Raw.RawStGenCheck.TM)) (sc : FinMap Bell Unit) (b3 outer lsF codeN jetsN callsN jhN outC : Noun) (b : Bell) (hshape : ctx = C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)) (hl2 : slot? 262143 outer = some Pill.layer2) (hout : slot? 7 outer = some outC) (hcode : slot? 14 lsF = some codeN) (hjets : slot? 2 lsF = some jetsN) (hcalls : slot? 30 lsF = some callsN) (hcs : Ana.Treap.get c.nary b = none → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (FinMap.setNoun sc) (C (C codeN (C jetsN callsN)) (C jhN (Frame.cacheNoun c)))) outC)) formula5 = some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun cT)))) :
    ∀ r, compiledNaryM c cT m b = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C (C b.toNoun (FinMap.setNoun sc)) ctx)) formula6 = some (Tone.zero (C (Straight.toNoun (r).1) (Frame.cacheNoun (r).2))) := by
  link_no_info (
  subst hshape
  unfold compiledNaryM; intro r he gul tr; cases hg : Ana.Treap.get c.nary b <;> simp only [hg, Option.some.injEq, Option.map_eq_some_iff] at he <;> (try specialize hcs hg) <;> (first | (obtain ⟨s, hs, rfl⟩ := he) | subst he); intros
  all_goals (try rw [compiled_nary_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s3/compiled-nary/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula11_fold, formula13_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gotByB_link, hg, cacheNoun_nary, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s3/compiled-nary/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula11_fold, formula13_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gotByB_link, hg, cacheNoun_nary, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, slotLit] | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gotByB_link, hg, cacheNoun_nary, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, slotLit]) <;> try link_simp [«s3/compiled-nary/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula11_fold, formula13_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gotByB_link, hg, cacheNoun_nary, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gotByB_link, hg, cacheNoun_nary, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gotByB_link, hg, cacheNoun_nary, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gotByB_link, hg, cacheNoun_nary, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, slotLit]))
  all_goals (try grind)
  )

end Gen.CompileScc
end Link
end Formalization
