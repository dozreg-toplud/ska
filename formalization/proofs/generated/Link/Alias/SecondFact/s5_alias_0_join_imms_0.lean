import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/join-imms/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Alias
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/alias/$/^0/join-imms/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev join_imms_loop_context : Knowledge := Knowledge.slotP store [true, true, true] «s5/alias/$/^0/join-imms/$/^0/$».row.k

theorem join_imms_loop_formula : store.env «s5/alias/$/^0/join-imms/$/^0/$».row.f = formula8 := bell8_formula

theorem join_imms_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/join-imms/$/^0/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s5/alias/$/^0/join-imms/$/^0/$».nomm := join_imms_loop_formula ▸ «s5/alias/$/^0/join-imms/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `loop` of `+join-imms`** (generated), in the call form: on its subject with the variables
`a b` any nouns that are their encodings, where the model `joinImmsP` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/join-imms/$/^0».link (lib : Lib) {ctx : Noun} (n : Nat) (a : ImmsTree) (b : ImmsTree) (hl2 : slot? 2097151 ctx = some Pill.layer2) :
    ∀ (rs : ImmsTree) (x_a x_b : Noun),
      fits store join_imms_loop_context ctx → joinImmsP n a b = some rs →
      x_a = (immsTreeNoun a) → x_b = (immsTreeNoun b) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C formula9 (C (C x_a x_b) ctx))) formula8
        = some (Tone.zero (immsTreeNoun rs)) := by
  link_no_info (
  fun_induction joinImmsP n a b <;> intro rs x_a x_b hctx he hx_a hx_b gul tr <;> subst hx_a hx_b
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    (try subst_vars)
    (try simp only [eq_self_iff_true, true_and] at *)
    (try (simp only [Option.some.injEq, Option.bind_eq_some_iff, reduceCtorEq] at *))
    (try (repeat link_cases_hyp))
    (try subst_vars)
    link_keep_induction_hyps
    (try rw [join_imms_loop_runs_nomm lib _ _ (by prove_fits)])
    (try (link_simp [«s5/alias/$/^0/join-imms/$/^0/$».nomm, formula8_fold, formula9_fold, formula9_fold_nested, immsTreeNoun_nil, immsTreeNoun_node, slotLit, intInA_link, setNoun_nil_eq, immsTreeNoun_eq, setNounA_eq, morT_eq, formula40, mor_link, formula41]))
    (try (simp only [gor_link, flag, gorT_eq, *]))
    (try (erw [intInA_link lib]))
    (try (link_simp [formula8_fold, formula9_fold, formula9_fold_nested, immsTreeNoun_nil, immsTreeNoun_node, slotLit, intInA_link, setNoun_nil_eq]))
    (try (link_unkeep_induction_hyps; link_rec (first | assumption | rfl | (simp [immsTreeNoun_nil, immsTreeNoun_node]; done)); link_keep_induction_hyps))
    (try (link_simp [formula8_fold, formula9_fold, formula9_fold_nested, immsTreeNoun_nil, immsTreeNoun_node, slotLit, intInA_link, setNoun_nil_eq]))
    (try (link_unkeep_induction_hyps; link_rec (first | assumption | rfl | (simp [immsTreeNoun_nil, immsTreeNoun_node]; done)); link_keep_induction_hyps))
    (try (link_simp [formula8_fold, formula9_fold, formula9_fold_nested, immsTreeNoun_nil, immsTreeNoun_node, slotLit, intInA_link, setNoun_nil_eq]))
    (try (exact uniImms_link lib _ _ _ (by assumption) _ _))
    (try link_unkeep_induction_hyps))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [join_imms_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/join-imms/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, immsTreeNoun_nil, immsTreeNoun_node, immsTreeNoun_eq, setNounA_eq, setNoun_nil_eq, morT_eq, gorT_eq, formula40, mor_link, formula41, gor_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/join-imms/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, immsTreeNoun_nil, immsTreeNoun_node, immsTreeNoun_eq, setNounA_eq, setNoun_nil_eq, morT_eq, gorT_eq, formula40, mor_link, formula41, gor_link, slotLit] | (rw [row23_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [immsTreeNoun_nil, immsTreeNoun_node, immsTreeNoun_eq, setNounA_eq, setNoun_nil_eq, morT_eq, gorT_eq, genNoun_fold, blob_fold]; done))) | (exact uniImms_link lib _ _ _ (by assumption) _ _) | (first | (exact intInA_link lib _ _ _ _) | (erw [intInA_link lib])) | (link_peek <;> (try link_norm [immsTreeNoun_nil, immsTreeNoun_node, immsTreeNoun_eq, setNounA_eq, setNoun_nil_eq, morT_eq, gorT_eq, formula40, mor_link, formula41, gor_link, slotLit]) <;> try link_simp [«s5/alias/$/^0/join-imms/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, immsTreeNoun_nil, immsTreeNoun_node, immsTreeNoun_eq, setNounA_eq, setNoun_nil_eq, morT_eq, gorT_eq, formula40, mor_link, formula41, gor_link, slotLit]) | link_context | link_split_if | (link_stuck [immsTreeNoun_nil, immsTreeNoun_node, immsTreeNoun_eq, setNounA_eq, setNoun_nil_eq, morT_eq, gorT_eq, formula40, mor_link, formula41, gor_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [immsTreeNoun_nil, immsTreeNoun_node, immsTreeNoun_eq, setNounA_eq, setNoun_nil_eq, morT_eq, gorT_eq, formula40, mor_link, formula41, gor_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
