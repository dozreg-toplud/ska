import proofs.generated.Link.SoftEmit.SecondFact.Common

/-
Table `SoftEmit`, arm `s6/comp/$/emir/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/emir/$` knows of the context of its gate. -/
noncomputable abbrev emir_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/emir/$».row.k

theorem emir_formula : store.env «s6/comp/$/emir/$».row.f = formula7 := bell7_formula

theorem emir_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emir/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s6/comp/$/emir/$».nomm := emir_formula ▸ «s6/comp/$/emir/$».runs_nomm lib gul t hx

/-- **The second fact of `+emir`** (generated): on the gate with the sample `[o blob]`, the Nock of the pill is `emir`. -/
theorem «s6/comp/$/emir».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store emir_context (C bat (C (genNoun g fr) pay))) (o : Nat) (blob : Blob) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) :
    ∀ r, emir o blob g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C (A o) blob.toNoun) (C bat (C (genNoun g fr) pay)))) formula7
      = some (Tone.zero (genNoun r.2 fr)) := by
  link_no_info (
  unfold emir; intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [emir_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/emir/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, formula50, putBy_link, putByT_link, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/emir/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, formula50, putBy_link, putByT_link, blob_fold, genNoun_fold] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [formula50, putBy_link, putByT_link, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/emir/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, formula50, putBy_link, putByT_link, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [formula50, putBy_link, putByT_link, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [formula50, putBy_link, putByT_link, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/emir».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {o : Nat} {blob : Blob} {r : (Unit) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store emir_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2)
    (he : emir o blob g = some r) (hx : x = (C (A o) blob.toNoun)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula7 (C x (C bat (C (genNoun g fr) pay)))) formula7 = some (Tone.zero (genNoun r.2 fr)) := by
  link_no_info (
  subst hx; exact «s6/comp/$/emir».link lib g hctx o blob hrun hl2 r he gul tr
  )

end Gen.SoftEmit
end Link
end Formalization
