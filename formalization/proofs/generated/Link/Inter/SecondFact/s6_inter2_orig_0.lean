import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_uni_need_ord
import proofs.generated.Link.Inter.SecondFact.s6_msg_need_ord_fix_aware

/-
Table `Inter`, arm `s6/inter2-orig/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inter
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/inter2-orig/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev inter2_orig_loop_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s6/inter2-orig/$/^0/$».row.k

theorem inter2_orig_loop_formula : store.env «s6/inter2-orig/$/^0/$».row.f = formula25 := bell25_formula

theorem inter2_orig_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-orig/$/^0/$».row.k x) :
    minkR lib gul t x formula25 = nommG lib gul t x «s6/inter2-orig/$/^0/$».nomm := inter2_orig_loop_formula ▸ «s6/inter2-orig/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `loop` of `+inter2-orig`** (generated), in the call form: on its subject with the variables
`fixes forks acc fix less` any nouns that are their encodings, where the model `origLoopH` returns, the Nock of the pill returns its value. -/
theorem «s6/inter2-orig/$/^0».link (lib : Lib) {ctx it : Noun} (fixes forks : List (I2 × I2)) (acc : NeedOrd) (fix : I2) (less : Lore) (hl1 : slot? 131071 ctx = some Pill.layer1) (h_orig : ∀ (i f : I2) (r : NeedOrd), i.size ≤ I2.sizeF forks → orig less i f = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula26 (C (C i.toNoun (C f.toNoun (C less.les.toNoun less.hel.toNoun))) ctx)) formula26 = some (Tone.zero r.toNoun)) :
    ∀ (rs : NeedOrd) (x_fixes x_forks x_acc x_fix x_less : Noun),
      fits store inter2_orig_loop_context ctx → origLoopH (orig less) less fix.sure forks fixes acc = some rs →
      x_fixes = (listNoun (fun x => (C x.1.toNoun x.2.toNoun)) fixes) → x_forks = (listNoun (fun x => (C x.1.toNoun x.2.toNoun)) forks) → x_acc = acc.toNoun → x_fix = fix.toNoun → x_less = less.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula25 (C x_fixes (C x_forks (C x_acc (C formula26 (C (C it (C x_fix x_less)) ctx)))))) formula25
        = some (Tone.zero rs.toNoun) := by
  link_no_info (
  fun_induction origLoopH (orig less) less fix.sure forks fixes acc <;> intro rs x_fixes x_forks x_acc x_fix x_less hctx he hx_fixes hx_forks hx_acc hx_fix hx_less gul tr <;> subst hx_fixes hx_forks hx_acc hx_fix hx_less
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    (try (
      have h_uni_need_ord : ∀ (x0 x1 : Noun), OrdIs x0 → OrdIs x1 → ∀ (gul : Noun) (tr : Trace),
            minkR lib gul tr (C formula11 (C (C x0 x1) ctx)) formula11 = some (Tone.zero (uniOrd (ordDec x0) (ordDec x1)).toNoun) := by
          intro x0 x1 h0 h1 gul tr
          have h := «s6/uni-need-ord».link lib (ctx := ctx) (by prove_fits!) (ordDec x0) (ordDec x1) gul tr
          rw [show (ordDec x0).toNoun = x0 from h0, show (ordDec x1).toNoun = x1 from h1] at h
          exact h
      skip))
    (try (
      have h_msg_need_ord_fix_aware : ∀ (a : NeedOrd) (b : NeedOrd) (fix : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula18 (C (C a.toNoun (C b.toNoun (C fix.toNoun less.toNoun))) ctx)) formula18
              = some (Tone.zero (msgFix a b fix less).toNoun) :=
          fun a b fix less gul tr => «s6/msg-need-ord-fix-aware».link lib (ctx := ctx) (by prove_fits!) a b fix less (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [fixEnd, consOrd, Lore.hed, Lore.tel, Lore.toNoun, link_need_ord_eq, ordWhole, ordHed, ordTel, capeHed, capeTel, caHed_capeHed, caTel_capeTel, Cape.toNoun] at h_msg_need_ord_fix_aware)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [inter2_orig_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inter2-orig/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/inter2-orig/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/uni-need-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done) | (first | (simp only [I2.sizeF]; omega) | (intro i1 f1 r1 a1; exact h_orig i1 f1 r1 (by simp only [I2.sizeF] at a1 ⊢; omega))))) | (link_rw («s6/msg-need-ord-fix-aware».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, nock_exec, *]; done) | (first | (simp only [I2.sizeF]; omega) | (intro i1 f1 r1 a1; exact h_orig i1 f1 r1 (by simp only [I2.sizeF] at a1 ⊢; omega))))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, genNoun_fold, blob_fold]; done) | (first | (simp only [I2.sizeF]; omega) | (intro i1 f1 r1 a1; exact h_orig i1 f1 r1 (by simp only [I2.sizeF] at a1 ⊢; omega))))) | (rw [h_uni_need_ord _ _ (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])]) | (link_peek <;> (try link_norm [listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) <;> try link_simp [«s6/inter2-orig/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) | link_context | link_split_if | (link_stuck [listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, I2_toNoun_mk, I2_sure_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
