import proofs.generated.Link.SoftEmit.SecondFact.Common

/-
Table `SoftEmit`, arm `s6/comp/$/soft-emit/$/^4/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-emit/$/^4/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev soft_emit_regs_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] «s6/comp/$/soft-emit/$/^4/$/^0/$».row.k

theorem soft_emit_regs_formula : store.env «s6/comp/$/soft-emit/$/^4/$/^0/$».row.f = formula36 := bell36_formula

theorem soft_emit_regs_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^4/$/^0/$».row.k x) :
    minkR lib gul t x formula36 = nommG lib gul t x «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm := soft_emit_regs_formula ▸ «s6/comp/$/soft-emit/$/^4/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `regs` of `+soft-emit`** (generated), in the call form: on its subject with the variables `n`
any nouns that are their encodings, the Nock of the pill is `reN`. -/
theorem «s6/comp/$/soft-emit/$/^4/$/^0».link (lib : Lib) {bat pay fr nx0 tp0 f00 fl0 lat0 hd0 tr0 op0 cu0 ax0 os0 : Noun} (n : Nat) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (List Nat) × Gen (TreapMap Hoon.mugF)) (x_n : Noun),
      fits store soft_emit_regs_context (C bat (C (genNoun g fr) pay)) → g.drop = false → reN (Map := TreapMap Hoon.mugF) n g = some rs →
      x_n = (A n) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula36 (C x_n (C nx0 (C tp0 (C f00 (C formula38 (C fl0 (C lat0 (C hd0 (C tr0 (C op0 (C cu0 (C ax0 (C formula42 (C os0 (C bat (C (genNoun g fr) pay))))))))))))))))) formula36
        = some (Tone.zero (C (listNoun A rs.1) (genNoun rs.2 fr))) := by
  link_no_info (
  fun_induction reN (Map := TreapMap Hoon.mugF) n <;> intro g rs x_n hctx hrun he hx_n gul tr <;> subst hx_n
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_emit_regs_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-emit/$/^4/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, formula57, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-emit/$/^4/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, formula57, blob_fold, genNoun_fold] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (dec_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | link_gen_open | (link_peek <;> (try link_norm [listNoun, formula57, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-emit/$/^4/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, formula57, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [listNoun, formula57, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, formula57, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
