import proofs.generated.Link.CoerceSoft.SecondFact.Common

/-
Table `CoerceSoft`, arm `s6/comp/$/rets-regs/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/rets-regs/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev rets_regs_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/comp/$/rets-regs/$/^0/$».row.k

theorem rets_regs_trap_formula : store.env «s6/comp/$/rets-regs/$/^0/$».row.f = formula11 := bell11_formula

theorem rets_regs_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rets-regs/$/^0/$».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «s6/comp/$/rets-regs/$/^0/$».nomm := rets_regs_trap_formula ▸ «s6/comp/$/rets-regs/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+rets-regs`** (generated), in the call form: on its subject with the variables `ret n out`
any nouns that are their encodings, the Nock of the pill is `regsL`. -/
theorem «s6/comp/$/rets-regs/$/^0».link (lib : Lib) {bat pay fr  : Noun} (ret : Rets) (n : Nat) (out : List Nat) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (List Nat) × Gen (TreapMap Hoon.mugF)) (x_ret x_n x_out : Noun),
      fits store rets_regs_trap_context (C bat (C (genNoun g fr) pay)) → g.drop = false → regsL (Map := TreapMap Hoon.mugF) n out g = some rs →
      x_ret = ret.toNoun → x_n = (A n) → x_out = (listNoun A out) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula11 (C x_out (C x_n (C formula12 (C x_ret (C bat (C (genNoun g fr) pay))))))) formula11
        = some (Tone.zero (C (listNoun A rs.1) (genNoun rs.2 fr))) := by
  link_no_info (
  fun_induction regsL (Map := TreapMap Hoon.mugF) n out <;> intro g rs x_ret x_n x_out hctx hrun he hx_ret hx_n hx_out gul tr <;> subst hx_ret hx_n hx_out
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [rets_regs_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/rets-regs/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, Rets.toNoun, Tag.formC, listNoun, formula23, flop_link, formula24, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/rets-regs/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, Rets.toNoun, Tag.formC, listNoun, formula23, flop_link, formula24, blob_fold, genNoun_fold] | (link_rw (dec_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Rets.toNoun, Tag.formC, listNoun, genNoun_fold, blob_fold]; done))) | link_gen_open | (link_peek <;> (try link_norm [Rets.toNoun, Tag.formC, listNoun, formula23, flop_link, formula24, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/rets-regs/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, Rets.toNoun, Tag.formC, listNoun, formula23, flop_link, formula24, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [Rets.toNoun, Tag.formC, listNoun, formula23, flop_link, formula24, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Rets.toNoun, Tag.formC, listNoun, formula23, flop_link, formula24, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

end Gen.CoerceSoft
end Link
end Formalization
