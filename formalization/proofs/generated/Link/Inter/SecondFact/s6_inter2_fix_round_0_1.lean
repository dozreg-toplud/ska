import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_uni_need_ord
import proofs.generated.Link.Inter.SecondFact.s6_msg_need_ord

/-
Table `Inter`, arm `s6/inter2-fix-round/$/^0/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/inter2-fix-round/$/^0/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev inter2_fix_round_step_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true] «s6/inter2-fix-round/$/^0/$/^1/$».row.k

theorem inter2_fix_round_step_formula : store.env «s6/inter2-fix-round/$/^0/$/^1/$».row.f = formula22 := bell22_formula

theorem inter2_fix_round_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-fix-round/$/^0/$/^1/$».row.k x) :
    minkR lib gul t x formula22 = nommG lib gul t x «s6/inter2-fix-round/$/^0/$/^1/$».nomm := inter2_fix_round_step_formula ▸ «s6/inter2-fix-round/$/^0/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+inter2-fix-round`** (generated), in the call form: on its subject with the variables
`y n parent less` any nouns that are their encodings, where the model `fixStep` returns, the Nock of the pill returns its value. -/
theorem «s6/inter2-fix-round/$/^0/$/^1».link (lib : Lib) {ctx kd pr pv : Noun} (y : I2) (n : I2) (parent : NeedOrd) (less : Lore) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (x_y x_n x_parent x_less : Noun),
      fits store inter2_fix_round_step_context ctx →
      x_y = y.toNoun → x_n = n.toNoun → x_parent = parent.toNoun → x_less = less.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula22 (C (C (C x_y x_n) x_parent) (C kd (C formula23 (C pr (C formula24 (C (C pv x_less) ctx))))))) formula22
        = some (Tone.zero (fixStep less y n parent).toNoun) := by
  link_no_info (
  intro x_y x_n x_parent x_less hctx hx_y hx_n hx_parent hx_less gul tr; subst hx_y hx_n hx_parent hx_less; unfold fixStep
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
      have h_msg_need_ord : ∀ (a : NeedOrd) (b : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula17 (C (C a.toNoun (C b.toNoun less.toNoun)) ctx)) formula17
              = some (Tone.zero (msgOrd a b less).toNoun) :=
          fun a b less gul tr => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) a b less (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [msgOne, msgNone, consOrd, Lore.hed, Lore.tel, Lore.toNoun, capeHed, capeTel, caHed_capeHed, caTel_capeTel, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, msgCapL, Cape.toNoun] at h_msg_need_ord)
      skip)))
  all_goals (try rw [inter2_fix_round_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inter2-fix-round/$/^0/$/^1/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/inter2-fix-round/$/^0/$/^1/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/uni-need-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/msg-need-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, nock_exec, *]; done) | (first | omega | (simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]; done)))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, genNoun_fold, blob_fold]; done))) | (rw [h_uni_need_ord _ _ (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])]) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) <;> try link_simp [«s6/inter2-fix-round/$/^0/$/^1/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, fixStep, I2_sure_mk, I2_toNoun_mk, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
