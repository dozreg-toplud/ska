import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_free_0_0

/-
Table `SoftEmit`, arm `s6/comp/$/soft-free/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftEmit
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/soft-free/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev soft_free_walk_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/comp/$/soft-free/$/^0/$».row.k

theorem soft_free_walk_formula : store.env «s6/comp/$/soft-free/$/^0/$».row.f = formula26 := bell26_formula

theorem soft_free_walk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$/^0/$».row.k x) :
    minkR lib gul t x formula26 = nommG lib gul t x «s6/comp/$/soft-free/$/^0/$».nomm := soft_free_walk_formula ▸ «s6/comp/$/soft-free/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `walk` of `+soft-free`** (generated), in the call form: on its subject with the variables
`todo seen las dfs` any nouns that are their encodings, where the model `softFreeT` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/soft-free/$/^0».link (lib : Lib) {ctx o0 : Noun} (blocks : TreapMap Hoon.mugF Blob) (n : Nat) (todo : List Nat) (seen : S) (las : Nat) (dfs : FinMap Nat Unit) (hbl : slot? 222 ctx = some (HoonMap.toNoun Blob.toNoun blocks)) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ (rs : Bool) (x_todo x_seen x_las x_dfs : Noun),
      fits store soft_free_walk_context ctx → softFreeT blocks las dfs n todo seen = some rs →
      x_todo = (listNoun A todo) → x_seen = (HoonSet.toNoun seen) → x_las = (A las) → x_dfs = (Ana.Treap.setNoun dfs) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula26 (C x_todo (C x_seen (C formula27 (C (C o0 (C x_las x_dfs)) ctx))))) formula26
        = some (Tone.zero (flag rs)) := by
  link_no_info (
  fun_induction softFreeT blocks las dfs n todo seen <;> intro rs x_todo x_seen x_las x_dfs hctx he hx_todo hx_seen hx_las hx_dfs gul tr <;> subst hx_todo hx_seen hx_las hx_dfs
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [soft_free_walk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-free/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, HoonSet.toNoun_empty, weld_one_link, weld_two_link, finNext, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula47, hasIn_link, hasInT_link, formula48, putIn_link, putInT_link, formula51, weld_link, formula66, formula67, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-free/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, HoonSet.toNoun_empty, weld_one_link, weld_two_link, finNext, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula47, hasIn_link, hasInT_link, formula48, putIn_link, putInT_link, formula51, weld_link, formula66, formula67, slotLit] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, HoonSet.toNoun_empty, genNoun_fold, blob_fold]; done))) | (link_rw (lien_link lib Pole.toNoun (softFreeHit dfs)) (first | rfl | (intro p hp gul tr; exact «s6/comp/$/soft-free/$/^0/$/^0».link lib p dfs (by first | assumption | (simp [nock_exec, *]; done)) _ _ (by first | assumption | prove_fits! | prove_fits_door! | link_part) rfl rfl gul tr) | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [listNoun, HoonSet.toNoun_empty, weld_one_link, weld_two_link, finNext, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula47, hasIn_link, hasInT_link, formula48, putIn_link, putInT_link, formula51, weld_link, formula66, formula67, slotLit]) <;> try link_simp [«s6/comp/$/soft-free/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, HoonSet.toNoun_empty, weld_one_link, weld_two_link, finNext, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula47, hasIn_link, hasInT_link, formula48, putIn_link, putInT_link, formula51, weld_link, formula66, formula67, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, HoonSet.toNoun_empty, weld_one_link, weld_two_link, finNext, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula47, hasIn_link, hasInT_link, formula48, putIn_link, putInT_link, formula51, weld_link, formula66, formula67, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, HoonSet.toNoun_empty, weld_one_link, weld_two_link, finNext, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula47, hasIn_link, hasInT_link, formula48, putIn_link, putInT_link, formula51, weld_link, formula66, formula67, slotLit]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
