import proofs.generated.Link.CoerceSoft.SecondFact.Common
import proofs.generated.Link.CoerceSoft.SecondFact.s6_comp_emir

/-
Table `CoerceSoft`, arm `s6/comp/$/emit/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceSoft
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/emit/$` knows of the context of its gate. -/
noncomputable abbrev emit_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/emit/$».row.k

theorem emit_formula : store.env «s6/comp/$/emit/$».row.f = formula1 := bell1_formula

theorem emit_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emit/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s6/comp/$/emit/$».nomm := emit_formula ▸ «s6/comp/$/emit/$».runs_nomm lib gul t hx

/-- **The second fact of `+emit`** (generated): on the gate with the sample `[blob]`, the Nock of the pill is `emit`. -/
theorem «s6/comp/$/emit».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store emit_context (C bat (C (genNoun g fr) pay))) (blob : Blob) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) :
    ∀ r, emit blob g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C blob.toNoun (C bat (C (genNoun g fr) pay)))) formula1
      = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  unfold emit; intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [oo, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [emit_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/emit/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/emit/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, blob_fold, genNoun_fold] | (rw [«s6/comp/$/emir».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [genNoun_fold, blob_fold]; done))]) | (link_peek <;> (try link_norm [blob_fold, genNoun_fold, oo, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/emit/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [blob_fold, genNoun_fold, oo, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/emit».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {blob : Blob} {r : (Nat) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store emit_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2)
    (he : emit blob g = some r) (hx : x = blob.toNoun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula1 (C x (C bat (C (genNoun g fr) pay)))) formula1 = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/emit».link lib g hctx blob hrun hl2 r he gul tr
  )

end Gen.CoerceSoft
end Link
end Formalization
