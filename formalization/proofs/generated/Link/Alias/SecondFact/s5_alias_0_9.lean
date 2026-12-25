import proofs.generated.Link.Alias.SecondFact.Common
import proofs.generated.Link.Alias.SecondFact.s5_alias_0_join_imms

/-
Table `Alias`, arm `s5/alias/$/^0/$/^9/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/alias/$/^0/$/^9/$` knows of the context of its gate. -/
noncomputable abbrev alias_jm_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/alias/$/^0/$/^9/$».row.k

theorem alias_jm_formula : store.env «s5/alias/$/^0/$/^9/$».row.f = formula13 := bell13_formula

theorem alias_jm_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/$/^9/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s5/alias/$/^0/$/^9/$».nomm := alias_jm_formula ▸ «s5/alias/$/^0/$/^9/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `jm` of `+alias`** (generated), in the call form: on its subject with the variables
`o1 acc` any nouns that are their encodings, where the model `jmStepT` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/$/^9».link (lib : Lib) {ctx sinfo spre : Noun} (imms : ImmsMaps) (o1 : Nat) (acc : FinMap Noun (FinMap Nat Unit)) (hl2 : slot? 2097151 ctx = some Pill.layer2) (himms : slot? 110 ctx = some (immsMapsN imms)) :
    ∀ (rs : FinMap Noun (FinMap Nat Unit)) (x_o1 x_acc : Noun),
      fits store alias_jm_context ctx → jmStepT imms acc o1 = some rs →
      x_o1 = (A o1) → x_acc = (jugN acc) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C (C x_o1 x_acc) (C sinfo (C spre ctx)))) formula13
        = some (Tone.zero (jugN rs)) := by
  link_no_info (
  intro rs x_o1 x_acc hctx he hx_o1 hx_acc gul tr; subst hx_o1 hx_acc; unfold jmStepT at he
  all_goals (
    (try (
      have h_join_imms : ∀ (a : FinMap Noun (FinMap Nat Unit)) (b : FinMap Noun (FinMap Nat Unit)) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C (C (jugN a) (jugN b)) ctx)) formula9
              = some (Tone.zero (jugN (joinImmsT a b))) :=
          fun a b gul tr => «s5/alias/$/^0/join-imms».link lib (ctx := ctx) (by prove_fits!) a b (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [alias_jm_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/$/^9/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, jmStepT, formula22, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/$/^9/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, jmStepT, formula22, slotLit] | (rw [row23_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/alias/$/^0/join-imms».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [jmStepT, formula22, slotLit]) <;> try link_simp [«s5/alias/$/^0/$/^9/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, jmStepT, formula22, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [jmStepT, formula22, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [jmStepT, formula22, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
