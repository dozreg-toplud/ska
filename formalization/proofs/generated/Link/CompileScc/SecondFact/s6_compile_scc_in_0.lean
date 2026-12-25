import proofs.generated.Link.CompileScc.SecondFact.Common

/-
Table `CompileScc`, arm `s6/compile-scc-in/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/compile-scc-in/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev compile_scc_in_pair_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/compile-scc-in/$/^0/$».row.k

theorem compile_scc_in_pair_formula : store.env «s6/compile-scc-in/$/^0/$».row.f = formula2 := bell2_formula

theorem compile_scc_in_pair_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-scc-in/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s6/compile-scc-in/$/^0/$».nomm := compile_scc_in_pair_formula ▸ «s6/compile-scc-in/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `pair` of `+compile-scc-in`** (generated), in the call form: on its subject with the variables
`b nary` any nouns that are their encodings, where the model `sccPairX` returns, the Nock of the pill returns its value. -/
theorem «s6/compile-scc-in/$/^0».link (lib : Lib) {ctx sc ls jh crest : Noun} (b : Bell) (nary : FinMap Bell (Straight Raw.RawStGenCheck.TM)) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ (rs : Bell × Straight Raw.RawStGenCheck.TM) (x_b x_nary : Noun),
      fits store compile_scc_in_pair_context ctx → sccPairX nary b = some rs →
      x_b = b.toNoun → x_nary = (FinMap.toNoun Straight.toNoun nary) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C x_b (C formula3 (C (C sc (C ls (C jh (C x_nary crest)))) ctx)))) formula2
        = some (Tone.zero (C (rs).1.toNoun (Straight.toNoun (rs).2))) := by
  link_no_info (
  intro rs x_b x_nary hctx he hx_b hx_nary gul tr; subst hx_b hx_nary; unfold sccPairX at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [compile_scc_in_pair_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/compile-scc-in/$/^0/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula10_fold, formula14_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, sccPairX, gotByB_link, formula30, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/compile-scc-in/$/^0/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula10_fold, formula14_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, sccPairX, gotByB_link, formula30, slotLit] | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, sccPairX, gotByB_link, formula30, slotLit]) <;> try link_simp [«s6/compile-scc-in/$/^0/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula10_fold, formula14_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, sccPairX, gotByB_link, formula30, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, sccPairX, gotByB_link, formula30, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, sccPairX, gotByB_link, formula30, slotLit]))
  all_goals (try grind)
  )

end Gen.CompileScc
end Link
end Formalization
