import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_uni_need_ord
import proofs.generated.Link.Inter.SecondFact.s6_need_inter2
import proofs.generated.Link.Inter.SecondFact.s6_inter2_fix_round_0_0
import proofs.generated.Link.Inter.SecondFact.s6_inter2_fix_round_0_1

/-
Table `Inter`, arm `s6/inter2-fix-round/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/inter2-fix-round/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev inter2_fix_round_round_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/inter2-fix-round/$/^0/$».row.k

theorem inter2_fix_round_round_formula : store.env «s6/inter2-fix-round/$/^0/$».row.f = formula23 := bell23_formula

theorem inter2_fix_round_round_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-fix-round/$/^0/$».row.k x) :
    minkR lib gul t x formula23 = nommG lib gul t x «s6/inter2-fix-round/$/^0/$».nomm := inter2_fix_round_round_formula ▸ «s6/inter2-fix-round/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `round` of `+inter2-fix-round`** (generated), in the call form: on its subject with the variables
`prev less parent` any nouns that are their encodings, where the model `fixRoundT` returns, the Nock of the pill returns its value. -/
theorem «s6/inter2-fix-round/$/^0».link (lib : Lib) {ctx : Noun} (prev : I2) (less : Lore) (parent : NeedOrd) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ (x_prev x_less x_parent : Noun),
      fits store inter2_fix_round_round_context ctx →
      x_prev = prev.toNoun → x_less = less.toNoun → x_parent = parent.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula23 (C x_parent (C formula24 (C (C x_prev x_less) ctx)))) formula23
        = some (Tone.zero (fixRoundT less prev parent).toNoun) := by
  link_no_info (
  intro x_prev x_less x_parent hctx hx_prev hx_less hx_parent gul tr; subst hx_prev hx_less hx_parent; unfold fixRoundT
  all_goals (
    revert gul tr parent
    induction prev using I2_ind
    rename_i s f ih
    intro parent gul tr
    have ih1 := fun p hp => (ih p hp).1
    have ih2 := fun p hp => (ih p hp).2
    clear ih
    (try (
      have h_uni_need_ord : ∀ (x0 x1 : Noun), OrdIs x0 → OrdIs x1 → ∀ (gul : Noun) (tr : Trace),
            minkR lib gul tr (C formula11 (C (C x0 x1) ctx)) formula11 = some (Tone.zero (uniOrd (ordDec x0) (ordDec x1)).toNoun) := by
          intro x0 x1 h0 h1 gul tr
          have h := «s6/uni-need-ord».link lib (ctx := ctx) (by prove_fits!) (ordDec x0) (ordDec x1) gul tr
          rw [show (ordDec x0).toNoun = x0 from h0, show (ordDec x1).toNoun = x1 from h1] at h
          exact h
      skip))
    (try (
      have h_need_inter2 : ∀ (sam : Noun) (hs : sam = C (C (A 1701736302) (A 0)) (A 0)) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula20 (C sam ctx)) formula20
              = some (Tone.zero (C (C (A 1701736302) (A 0)) (A 0))) :=
          fun sam hs gul tr => «s6/need-inter2».link lib (ctx := ctx) (by prove_fits!) sam hs (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      skip)))
  all_goals (try rw [inter2_fix_round_round_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inter2-fix-round/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/inter2-fix-round/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun] | (link_rw (turnT_link lib (pn := fun (p : I2 × I2) => (C (p.1).toNoun (p.2).toNoun)) (pb := fun (y : I2 × I2) => (C y.1.toNoun y.2.toNoun)) (F := fun (p : I2 × I2) => kidPair less (uniOrd parent s) (p.1) (p.2))) (first | assumption | rfl | (intro p hp gul tr; refine «s6/inter2-fix-round/$/^0/$/^0».link lib (p.1) (p.2) ((uniOrd parent s)) (less) ?_ ?_ ?_ ?_ _ _ _ _ ?_ rfl rfl rfl rfl gul tr; (· first | assumption | (simp [nock_exec, *]; done)); (· first | assumption | (simp [nock_exec, *]; done)); (· prove_fits!); (· prove_fits!); (· first | prove_fits! | prove_fits_door!)) | (simp [listNoun]; done))) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/uni-need-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/need-inter2».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (link_rw (rollT_link lib (pn := fun (p : I2 × I2) => (C (p.1).toNoun (p.2).toNoun)) (toN := fun s : NeedOrd => s.toNoun) (f := fun (p : I2 × I2) (s : NeedOrd) => fixStep less (p.1) (p.2) s)) (first | assumption | rfl | (intro p hp s gul tr; exact «s6/inter2-fix-round/$/^0/$/^1».link lib (p.1) (p.2) (s) (less) hl1 _ _ _ _ (by prove_fits_door) rfl rfl rfl rfl gul tr) | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, flag, HoonSet.toNoun_empty]; done))) | (rw [h_uni_need_ord _ _ (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])]) | (link_peek <;> (try link_norm [Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) <;> try link_simp [«s6/inter2-fix-round/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) | link_context | link_split_if | (link_stuck [Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, fixRound_mk, I2_toNoun_mk, I2_sure_mk, formula60, formula61, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
