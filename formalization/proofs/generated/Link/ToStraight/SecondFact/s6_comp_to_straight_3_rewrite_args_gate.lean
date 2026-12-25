import proofs.generated.Link.ToStraight.SecondFact.Common
import proofs.generated.Link.ToStraight.SecondFact.s6_comp_to_straight_3_rer

/-
Table `ToStraight`, arm `s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.ToStraight
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$` knows of the context of its gate. -/
noncomputable abbrev rewrite_args_gate_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row.k

theorem rewrite_args_gate_formula : store.env «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row.f = formula5 := bell5_formula

theorem rewrite_args_gate_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm := rewrite_args_gate_formula ▸ «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».runs_nomm lib gul t hx

/-- **The second fact of the gate `gate` of `+rewrite-args`** (generated), in the call form: on its subject with the variables `a`
any nouns that are their encodings, the Nock of the pill is `rewriteArg`. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate».link (lib : Lib) {bat pay j0 : Noun} {g0 : (Nat × TreapMap Hoon.mugF Nat)} {renS renC upS upC : Noun} (cond : TreapMap Hoon.mugF (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (a : Option Nat) (hprox : slot? 254 pay = some (flag proxies)) (hrunf : slot? 14 pay = some (flag run)) (hrenS : slot? 6 pay = some (C formula16 (C renS renC))) (hupS : slot? 510 pay = some (C formula14 (C upS upC))) (hl2 : slot? 2147483647 pay = some Pill.layer2) (hren : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (A a) renC)) formula16 = some (Tone.zero (A (ren a)))) (hunp : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (A a) upC)) formula14 = some (Tone.zero (A (unproxy cond a)))) :
    ∀ (g : (Nat × TreapMap Hoon.mugF Nat)) (rs : (Option Nat) × (Nat × TreapMap Hoon.mugF Nat)) (x_a : Noun),
      fits store rewrite_args_gate_context (C bat (C (rmNoun g0) pay)) → rewriteArg (rer cond proxies run ren) a g = some rs →
      x_a = (unitNoun A a) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C x_a (rmNoun g)) (C formula6 (C j0 (C bat (C (rmNoun g0) pay)))))) formula5
        = some (Tone.zero (C (unitNoun A rs.1) (rmNoun rs.2))) := by
  link_no_info (
  intro g rs x_a hctx he hx_a gul tr; subst hx_a; unfold rewriteArg at he
  all_goals (
    rcases a with _ | a)
  all_goals (obtain ⟨g_n, g_m⟩ := g)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [rewrite_args_gate_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula41_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula42_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, unitNoun_link_none, unitNoun_link_some, blob_fold, rmNoun_fold, liftR])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula41_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula42_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, unitNoun_link_none, unitNoun_link_some, blob_fold, rmNoun_fold, liftR] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row49_runs_nomm lib _ _ (by prove_fits)]) | (rw [row50_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/to-straight/$/^3/rer».link_at_call lib (by prove_fits_door) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | rfl | (simp [rmNoun_fold]; done))]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [unitNoun_link_none, unitNoun_link_some, rmNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [unitNoun_link_none, unitNoun_link_some, blob_fold, rmNoun_fold, liftR, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR]) <;> try link_simp [«s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula41_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula42_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, unitNoun_link_none, unitNoun_link_some, blob_fold, rmNoun_fold, liftR]) | link_context | (link_split_sym at he) | (link_stuck [unitNoun_link_none, unitNoun_link_some, blob_fold, rmNoun_fold, liftR, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, blob_fold, rmNoun_fold, liftR]))
  all_goals (try grind)
  )

end Gen.ToStraight
end Link
end Formalization
