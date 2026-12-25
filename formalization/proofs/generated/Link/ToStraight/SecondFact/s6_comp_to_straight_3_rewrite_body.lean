import proofs.generated.Link.ToStraight.SecondFact.Common
import proofs.generated.Link.ToStraight.SecondFact.s7_pole
import proofs.generated.Link.ToStraight.SecondFact.s6_comp_to_straight_3_rewrite_body_0

/-
Table `ToStraight`, arm `s6/comp/$/to-straight/$/^3/rewrite-body/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/to-straight/$/^3/rewrite-body/$` knows of the context of its gate. -/
noncomputable abbrev rewrite_body_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/to-straight/$/^3/rewrite-body/$».row.k

theorem rewrite_body_formula : store.env «s6/comp/$/to-straight/$/^3/rewrite-body/$».row.f = formula10 := bell10_formula

theorem rewrite_body_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-body/$».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm := rewrite_body_formula ▸ «s6/comp/$/to-straight/$/^3/rewrite-body/$».runs_nomm lib gul t hx

/-- **The second fact of `+rewrite-body`** (generated): on the gate with the sample `[bod]`, the Nock of the pill is `rewriteBody`. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-body».link (lib : Lib) {bat pay : Noun} (g : (Nat × TreapMap Hoon.mugF Nat)) (hctx : fits store rewrite_body_context (C bat (C (rmNoun g) pay))) {renS renC upS upC : Noun} (cond : TreapMap Hoon.mugF (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (bod : List Pole) (hprox : slot? 254 pay = some (flag proxies)) (hrunf : slot? 14 pay = some (flag run)) (hrenS : slot? 6 pay = some (C formula16 (C renS renC))) (hupS : slot? 510 pay = some (C formula14 (C upS upC))) (hl2 : slot? 2147483647 pay = some Pill.layer2) (hren : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (A a) renC)) formula16 = some (Tone.zero (A (ren a)))) (hunp : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (A a) upC)) formula14 = some (Tone.zero (A (unproxy cond a)))) :
    ∀ r, rewriteBody (rer cond proxies run ren) bod g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C (listNoun Pole.toNoun bod) (C bat (C (rmNoun g) pay)))) formula10
      = some (Tone.zero (C (listNoun Pole.toNoun r.1) (rmNoun r.2))) := by
  link_no_info (
  (try (
    have h_pole : ∀ (g' : (Nat × TreapMap Hoon.mugF Nat)) (sam : Noun) (hs : sam = C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0))))), ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula8 (C sam (C bat (C (rmNoun g') pay)))) formula8 = some (Tone.zero (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) :=
        fun g' sam hs gul tr => «s7/pole».link lib (ctx := (C bat (C (rmNoun g') pay))) (by prove_fits_door!) sam hs  gul tr
    skip))
  unfold rewriteBody; intro r he gul tr; replace he := (spinT_mapM (rewriteOp (rer cond proxies run ren)) bod g).trans he; obtain ⟨R, g'⟩ := r; rcases bod with _ | ⟨a, t⟩ <;> (try (simp only [Hoon.spinT, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨hR, hg⟩ := he; subst hR; subst hg)); intros
  all_goals (obtain ⟨g_n, g_m⟩ := g)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [rewrite_body_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula41_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula42_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, nil_eq_listNoun_any, listNoun_eq_nil_any, formula51, spinArm_link, formula54, blob_fold, rmNoun_fold, liftR])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula41_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula42_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, nil_eq_listNoun_any, listNoun_eq_nil_any, formula51, spinArm_link, formula54, blob_fold, rmNoun_fold, liftR] | (link_rw (spin_link lib (pn := fun (p : Pole) => p.toNoun) (pb := fun (y : Pole) => y.toNoun) (toN := fun (s : (Nat × TreapMap Hoon.mugF Nat)) => rmNoun s) (gf := fun (p : Pole) (s : (Nat × TreapMap Hoon.mugF Nat)) => (rewriteOp (rer cond proxies run ren) p) s) (I := fun _ => True)) (first | assumption | rfl | trivial | (intro p s r hi h; exact True.intro) | (intro p hp s r hi h gul tr; refine «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0».link lib (cond) (proxies) (run) (ren) (p) hprox hrunf (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) hl2 (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) s r _ ?_ h rfl gul tr; prove_fits_door) | (simp [Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, listNoun, rmNoun_fold, blob_fold]; done))) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row49_runs_nomm lib _ _ (by prove_fits)]) | (rw [row50_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s7/pole».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [nil_eq_listNoun_any, listNoun_eq_nil_any, formula51, spinArm_link, formula54, blob_fold, rmNoun_fold, liftR, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR]) <;> try link_simp [«s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula41_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula42_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, nil_eq_listNoun_any, listNoun_eq_nil_any, formula51, spinArm_link, formula54, blob_fold, rmNoun_fold, liftR]) | link_context | link_split_if | (link_stuck [nil_eq_listNoun_any, listNoun_eq_nil_any, formula51, spinArm_link, formula54, blob_fold, rmNoun_fold, liftR, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftR] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [nil_eq_listNoun_any, listNoun_eq_nil_any, formula51, spinArm_link, formula54, blob_fold, rmNoun_fold, liftR]))
  all_goals (try grind)
  )

theorem «s6/comp/$/to-straight/$/^3/rewrite-body».link_at_call (lib : Lib) {bat pay : Noun} {g : (Nat × TreapMap Hoon.mugF Nat)} {renS renC upS upC : Noun} {cond : TreapMap Hoon.mugF (Nat × List Nat)} {proxies run : Bool} {ren : Nat → Nat} {bod : List Pole} {r : (List Pole) × (Nat × TreapMap Hoon.mugF Nat)} {x : Noun}
    (hctx : fits store rewrite_body_context (C bat (C (rmNoun g) pay))) (hrenS : slot? 6 pay = some (C formula16 (C renS renC))) (hupS : slot? 510 pay = some (C formula14 (C upS upC))) (hl2 : slot? 2147483647 pay = some Pill.layer2) (hren : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (A a) renC)) formula16 = some (Tone.zero (A (ren a)))) (hunp : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (A a) upC)) formula14 = some (Tone.zero (A (unproxy cond a))))
    (he : rewriteBody (rer cond proxies run ren) bod g = some r) (hprox : slot? 254 pay = some (flag proxies)) (hrunf : slot? 14 pay = some (flag run)) (hx : x = (listNoun Pole.toNoun bod)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula10 (C x (C bat (C (rmNoun g) pay)))) formula10 = some (Tone.zero (C (listNoun Pole.toNoun r.1) (rmNoun r.2))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/to-straight/$/^3/rewrite-body».link lib g hctx cond proxies run ren bod hprox hrunf hrenS hupS hl2 hren hunp r he gul tr
  )

end Gen.ToStraight
end Link
end Formalization
