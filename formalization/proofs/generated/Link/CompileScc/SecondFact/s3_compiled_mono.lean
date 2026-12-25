import proofs.generated.Link.CompileScc.SecondFact.Common

/-
Table `CompileScc`, arm `s3/compiled-mono/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s3/compiled-mono/$` knows of the context of its gate. -/
noncomputable abbrev compiled_mono_context : Knowledge := Knowledge.slotP store [true, true] «s3/compiled-mono/$».row.k

theorem compiled_mono_formula : store.env «s3/compiled-mono/$».row.f = formula8 := bell8_formula

theorem compiled_mono_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compiled-mono/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s3/compiled-mono/$».nomm := compiled_mono_formula ▸ «s3/compiled-mono/$».runs_nomm lib gul t hx

/-- **The second fact of `+compiled-mono`** (generated): on the gate with the sample `[b scc]`, the Nock of the pill is `compiledMonoM`. -/
theorem «s3/compiled-mono».link (lib : Lib) {ctx : Noun} (hctx : fits store compiled_mono_context ctx) (c cT : CacheX) (s : Straight Raw.RawStGenCheck.TM) (nmN : Noun) (sc : FinMap Bell Unit) (b3 outer lsF codeN jetsN callsN jhN outC : Noun) (b : Bell) (hshape : ctx = C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)) (hl2 : slot? 262143 outer = some Pill.layer2) (hout : slot? 7 outer = some outC) (hcode : slot? 14 lsF = some codeN) (hjets : slot? 2 lsF = some jetsN) (hcalls : slot? 30 lsF = some callsN) (hcu : Ana.Treap.get c.mono b = none → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C b.toNoun (C (FinMap.setNoun sc) (C (C codeN (C jetsN callsN)) (C jhN (Frame.cacheNoun c))))) outC)) formula7 = some (Tone.zero (C (C (Straight.toNoun s) nmN) (Frame.cacheNoun cT)))) :
    ∀ r, compiledMonoM c cT s b = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C (C b.toNoun (FinMap.setNoun sc)) ctx)) formula8 = some (Tone.zero (C (Straight.toNoun (r).1) (Frame.cacheNoun (r).2))) := by
  link_no_info (
  subst hshape
  unfold compiledMonoM; intro r he gul tr; cases hg : Ana.Treap.get c.mono b <;> simp only [hg, Option.some.injEq] at he <;> (try specialize hcu hg) <;> subst he; intros
  all_goals (try rw [compiled_mono_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s3/compiled-mono/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula12_fold, formula14_fold, formula16_fold, formula20_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, putByB_link, hg, cacheNoun_mono, cacheNoun_edit_mono, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula33, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s3/compiled-mono/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula12_fold, formula14_fold, formula16_fold, formula20_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, putByB_link, hg, cacheNoun_mono, cacheNoun_edit_mono, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula33, putBy_link, putByT_link, slotLit] | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, putByB_link, hg, cacheNoun_mono, cacheNoun_edit_mono, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula33, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s3/compiled-mono/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula12_fold, formula14_fold, formula16_fold, formula20_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, putByB_link, hg, cacheNoun_mono, cacheNoun_edit_mono, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula33, putBy_link, putByT_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, putByB_link, hg, cacheNoun_mono, cacheNoun_edit_mono, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula33, putBy_link, putByT_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, putByB_link, hg, cacheNoun_mono, cacheNoun_edit_mono, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula33, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, putByB_link, hg, cacheNoun_mono, cacheNoun_edit_mono, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula33, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s6/comp/$/callee-compiled/$ s3/compiled-nary/$ s3/compiled-mono/$

end Gen.CompileScc
end Link
end Formalization
