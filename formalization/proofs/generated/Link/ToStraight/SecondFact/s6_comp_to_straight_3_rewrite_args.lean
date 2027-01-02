import proofs.generated.Link.ToStraight.SecondFact.Common
import proofs.generated.Link.ToStraight.SecondFact.s6_comp_to_straight_3_rewrite_args_gate

/-
Table `ToStraight`, arm `s6/comp/$/to-straight/$/^3/rewrite-args/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/to-straight/$/^3/rewrite-args/$` knows of the context of its gate. -/
noncomputable abbrev rewrite_args_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/to-straight/$/^3/rewrite-args/$».row.k

theorem rewrite_args_formula : store.env «s6/comp/$/to-straight/$/^3/rewrite-args/$».row.f = formula6 := bell6_formula

theorem rewrite_args_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-args/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm := rewrite_args_formula ▸ «s6/comp/$/to-straight/$/^3/rewrite-args/$».runs_nomm lib gul t hx

/-- **The second fact of `+rewrite-args`** (generated): on the gate with the sample `[j]`, the Nock of the pill is `rewriteArgs`. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-args».link (lib : Lib) {bat pay : Noun} (g : (Nat × TreapMap Hoon.mugF Nat)) (hctx : fits store rewrite_args_context (C bat (C (rmNoun g) pay))) {renS renC upS upC : Noun} (cond : TreapMap Hoon.mugF (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (j : Jmp) (hprox : slot? 254 pay = some (flag proxies)) (hrunf : slot? 14 pay = some (flag run)) (hrenS : slot? 6 pay = some (C formula16 (C renS renC))) (hupS : slot? 510 pay = some (C formula14 (C upS upC))) (hl2 : slot? 2147483647 pay = some Pill.layer2) (hren : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (A a) renC)) formula16 = some (Tone.zero (A (ren a)))) (hunp : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (A a) upC)) formula14 = some (Tone.zero (A (unproxy cond a)))) :
    ∀ r, rewriteArgs (rer cond proxies run ren) j g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C j.toNoun (C bat (C (rmNoun g) pay)))) formula6
      = some (Tone.zero (C r.1.toNoun (rmNoun r.2))) := by
  link_no_info (
  rw [rewriteArgs_eq]; intro r he gul tr; obtain ⟨R, g'⟩ := r; obtain ⟨ja, jt⟩ := j; rcases ja with _ | ⟨a, t⟩ <;> dsimp only at he <;> (first | (rw [ite_eq_left rfl] at he) | (rw [ite_eq_right (List.cons_ne_nil _ _), show List.mapM (rewriteArg (rer cond proxies run ren)) (a :: t) = (fun s => Hoon.spinT (fun x s => rewriteArg (rer cond proxies run ren) x s) (a :: t) s) from funext (fun s => (spinT_mapM _ _ s).symm)] at he)); intros
  all_goals (obtain ⟨g_n, g_m⟩ := g)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [rewrite_args_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula47_fold, formula28_fold, formula45_fold, formula46_fold, formula29_fold, formula40_fold, formula44_fold, formula30_fold, formula43_fold, formula31_fold, formula42_fold, formula32_fold, formula41_fold, formula33_fold, formula34_fold, formula30_canon, formula31_canon, formula32_canon, formula2_fold_nested, formula22_fold_nested, Jmp.toNoun_mk, nil_eq_listNoun_any, listNoun_eq_nil_any, formula50, spinArm_link, formula51, blob_fold, rmNoun_fold, liftR])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula47_fold, formula28_fold, formula45_fold, formula46_fold, formula29_fold, formula40_fold, formula44_fold, formula30_fold, formula43_fold, formula31_fold, formula42_fold, formula32_fold, formula41_fold, formula33_fold, formula34_fold, formula30_canon, formula31_canon, formula32_canon, formula2_fold_nested, formula22_fold_nested, Jmp.toNoun_mk, nil_eq_listNoun_any, listNoun_eq_nil_any, formula50, spinArm_link, formula51, blob_fold, rmNoun_fold, liftR] | (link_rw (spin_link lib (pn := fun (p : Option Nat) => (unitNoun A p)) (pb := fun (y : Option Nat) => (unitNoun A y)) (toN := fun (s : (Nat × TreapMap Hoon.mugF Nat)) => rmNoun s) (gf := fun (p : Option Nat) (s : (Nat × TreapMap Hoon.mugF Nat)) => (rewriteArg (rer cond proxies run ren) p) s) (I := fun _ => True)) (first | assumption | rfl | trivial | (intro p s r hi h; exact True.intro) | (intro p hp s r hi h gul tr; refine «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate».link lib (cond) (proxies) (run) (ren) (p) hprox hrunf (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) hl2 (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) s r _ ?_ h rfl gul tr; prove_fits_door) | (simp [unitNoun_link_none, unitNoun_link_some, listNoun, rmNoun_fold, blob_fold]; done))) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Jmp.toNoun_mk, nil_eq_listNoun_any, listNoun_eq_nil_any, formula50, spinArm_link, formula51, blob_fold, rmNoun_fold, liftR, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR]) <;> try link_simp [«s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula47_fold, formula28_fold, formula45_fold, formula46_fold, formula29_fold, formula40_fold, formula44_fold, formula30_fold, formula43_fold, formula31_fold, formula42_fold, formula32_fold, formula41_fold, formula33_fold, formula34_fold, formula30_canon, formula31_canon, formula32_canon, formula2_fold_nested, formula22_fold_nested, Jmp.toNoun_mk, nil_eq_listNoun_any, listNoun_eq_nil_any, formula50, spinArm_link, formula51, blob_fold, rmNoun_fold, liftR]) | link_context | link_split_if | (link_stuck [Jmp.toNoun_mk, nil_eq_listNoun_any, listNoun_eq_nil_any, formula50, spinArm_link, formula51, blob_fold, rmNoun_fold, liftR, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, nil_eq_listNoun_any, listNoun_eq_nil_any, formula50, spinArm_link, formula51, blob_fold, rmNoun_fold, liftR]))
  all_goals (try grind)
  )

theorem «s6/comp/$/to-straight/$/^3/rewrite-args».link_at_call (lib : Lib) {bat pay : Noun} {g : (Nat × TreapMap Hoon.mugF Nat)} {renS renC upS upC : Noun} {cond : TreapMap Hoon.mugF (Nat × List Nat)} {proxies run : Bool} {ren : Nat → Nat} {j : Jmp} {r : (Jmp) × (Nat × TreapMap Hoon.mugF Nat)} {x : Noun}
    (hctx : fits store rewrite_args_context (C bat (C (rmNoun g) pay))) (hrenS : slot? 6 pay = some (C formula16 (C renS renC))) (hupS : slot? 510 pay = some (C formula14 (C upS upC))) (hl2 : slot? 2147483647 pay = some Pill.layer2) (hren : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (A a) renC)) formula16 = some (Tone.zero (A (ren a)))) (hunp : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (A a) upC)) formula14 = some (Tone.zero (A (unproxy cond a))))
    (he : rewriteArgs (rer cond proxies run ren) j g = some r) (hprox : slot? 254 pay = some (flag proxies)) (hrunf : slot? 14 pay = some (flag run)) (hx : x = j.toNoun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula6 (C x (C bat (C (rmNoun g) pay)))) formula6 = some (Tone.zero (C r.1.toNoun (rmNoun r.2))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/to-straight/$/^3/rewrite-args».link lib g hctx cond proxies run ren j hprox hrunf hrenS hupS hl2 hren hunp r he gul tr
  )

end Gen.ToStraight
end Link
end Formalization
