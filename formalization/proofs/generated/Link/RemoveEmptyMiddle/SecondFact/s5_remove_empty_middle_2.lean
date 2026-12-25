import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_2_0

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveEmptyMiddle
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-empty-middle/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev remove_empty_middle_loop_context : Knowledge := Knowledge.slotP store [] «s5/remove-empty-middle/$/^2/$».row.k

theorem remove_empty_middle_loop_formula : store.env «s5/remove-empty-middle/$/^2/$».row.f = formula8 := bell8_formula

theorem remove_empty_middle_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s5/remove-empty-middle/$/^2/$».nomm := remove_empty_middle_loop_formula ▸ «s5/remove-empty-middle/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `loop` of `+remove-empty-middle`** (generated), in the call form: on its subject with the variables
`` any nouns that are their encodings, where the model `middleLoopL` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-empty-middle/$/^2».link (lib : Lib) {ctx : Noun} (bl : TreapMap Hoon.mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) (fuel : Nat) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hb : slot? 30 ctx = some (HoonMap.toNoun Blob.toNoun bl)) (hrd : slot? 6 ctx = some (jugN rd)) :
    ∀ (rs : Bool × TreapMap Hoon.mugF Blob),
      fits store remove_empty_middle_loop_context ctx → middleLoopL bl rd fuel = some rs →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (ctx) formula8
        = some (Tone.zero (C (flag rs.1) (HoonMap.toNoun Blob.toNoun rs.2))) := by
  link_no_info (
  intro rs  hctx he  gul tr; unfold middleLoopL at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [remove_empty_middle_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^2/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, HoonMap.toNoun_empty, flag, formula24, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^2/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, HoonMap.toNoun_empty, flag, formula24, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (repByK_link lib Blob.toNoun (fun (s : Bool × TreapMap Hoon.mugF Blob) => C (flag s.1) (HoonMap.toNoun Blob.toNoun s.2)) (fun k s => (HoonMap.get bl k).bind fun b => middleStepL bl rd fuel k b s.1 s.2) (fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro k v hk s s2 hi h gul tr; simp only [hk, Option.bind_some] at h; exact «s5/remove-empty-middle/$/^2/$/^0».link lib bl rd fuel k v s.1 s.2 hl2 hb hrd s2 _ _ _ _ (by first | assumption | prove_fits_door | prove_fits) h rfl rfl rfl rfl gul tr) | (simp [flag, HoonMap.toNoun_empty, middleLoopL, middleLoopK] at *; done) | (unfold middleLoopL middleLoopK at *; assumption))) | (link_peek <;> (try link_norm [HoonMap.toNoun_empty, flag, formula24, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^2/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, HoonMap.toNoun_empty, flag, formula24, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [HoonMap.toNoun_empty, flag, formula24, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonMap.toNoun_empty, flag, formula24, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
