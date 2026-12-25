import proofs.generated.Link.OptimizeOnce.SecondFact.Common

/-
Table `OptimizeOnce`, arm `s5/remove-hops/$/^0/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.OptimizeOnce
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-hops/$/^0/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev remove_hops_seg_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] «s5/remove-hops/$/^0/$/^0/$/^0/$».row.k

theorem remove_hops_seg_formula : store.env «s5/remove-hops/$/^0/$/^0/$/^0/$».row.f = formula6 := bell6_formula

theorem remove_hops_seg_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-hops/$/^0/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s5/remove-hops/$/^0/$/^0/$/^0/$».nomm := remove_hops_seg_formula ▸ «s5/remove-hops/$/^0/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `seg` of `+remove-hops`** (generated), in the call form: on its subject with the variables
`args_a args_b ops` any nouns that are their encodings, where the model `hopSegO` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-hops/$/^0/$/^0/$/^0».link (lib : Lib) {ctx sb1 spre so1 ssegs sbnew sonew ssam smain : Noun} (args_a : List (Option Nat)) (args_b : List Nat) (ops : List Pole) :
    ∀ (rs : List Pole) (x_args_a x_args_b x_ops : Noun),
      fits store remove_hops_seg_context ctx → hopSegO args_a args_b ops = some rs →
      x_args_a = (listNoun (unitNoun A) args_a) → x_args_b = (listNoun A args_b) → x_ops = (listNoun Pole.toNoun ops) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C x_ops (C x_args_b (C x_args_a (C sb1 (C spre (C so1 (C formula7 (C ssegs (C sbnew (C sonew (C formula8 (C ssam (C formula9 (C smain ctx))))))))))))))) formula6
        = some (Tone.zero (listNoun Pole.toNoun rs)) := by
  link_no_info (
  fun_induction hopSegO args_a args_b ops <;> intro rs x_args_a x_args_b x_ops hctx he hx_args_a hx_args_b hx_ops gul tr <;> subst hx_args_a hx_args_b hx_ops
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [remove_hops_seg_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-hops/$/^0/$/^0/$/^0/$».nomm, «row32/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula18_fold, formula20_fold, formula21_fold, formula32_fold, formula2_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, Pole.toNoun_imm, Pole.toNoun_mov, Tag.imm, Tag.mov])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-hops/$/^0/$/^0/$/^0/$».nomm, «row32/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula18_fold, formula20_fold, formula21_fold, formula32_fold, formula2_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, Pole.toNoun_imm, Pole.toNoun_mov, Tag.imm, Tag.mov] | (rw [row32_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, Pole.toNoun_imm, Pole.toNoun_mov, Tag.imm, Tag.mov]) <;> try link_simp [«s5/remove-hops/$/^0/$/^0/$/^0/$».nomm, «row32/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula18_fold, formula20_fold, formula21_fold, formula32_fold, formula2_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, Pole.toNoun_imm, Pole.toNoun_mov, Tag.imm, Tag.mov]) | link_context | link_split_if | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, Pole.toNoun_imm, Pole.toNoun_mov, Tag.imm, Tag.mov])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, Pole.toNoun_imm, Pole.toNoun_mov, Tag.imm, Tag.mov]))
  all_goals (try grind)
  )

end Gen.OptimizeOnce
end Link
end Formalization
