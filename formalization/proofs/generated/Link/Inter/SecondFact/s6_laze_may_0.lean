import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_need_inter2
import proofs.generated.Link.Inter.SecondFact.s6_laze_may_0_0

/-
Table `Inter`, arm `s6/laze-may/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/laze-may/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev laze_may_may_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/laze-may/$/^0/$».row.k

theorem laze_may_may_formula : store.env «s6/laze-may/$/^0/$».row.f = formula36 := bell36_formula

theorem laze_may_may_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/laze-may/$/^0/$».row.k x) :
    minkR lib gul t x formula36 = nommG lib gul t x «s6/laze-may/$/^0/$».nomm := laze_may_may_formula ▸ «s6/laze-may/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `may` of `+laze-may`** (generated), in the call form: on its subject with the variables
`intr` any nouns that are their encodings, where the model `mayGoT` returns, the Nock of the pill returns its value. -/
theorem «s6/laze-may/$/^0».link (lib : Lib) {ctx lz ls : Noun} (intr : I2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (x_intr : Noun),
      fits store laze_may_may_context ctx →
      x_intr = intr.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula36 (C x_intr (C formula37 (C (C lz ls) ctx)))) formula36
        = some (Tone.zero (mayGoT intr).toNoun) := by
  link_no_info (
  intro x_intr hctx hx_intr gul tr; subst hx_intr; unfold mayGoT
  all_goals (
    revert gul tr
    induction intr using I2_ind
    rename_i s f ih
    intro gul tr
    have ih1 := fun p hp => (ih p hp).1
    have ih2 := fun p hp => (ih p hp).2
    clear ih
    (try (
      have h_need_inter2 : ∀ (sam : Noun) (hs : sam = C (C (A 1701736302) (A 0)) (A 0)) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula20 (C sam ctx)) formula20
              = some (Tone.zero (C (C (A 1701736302) (A 0)) (A 0))) :=
          fun sam hs gul tr => «s6/need-inter2».link lib (ctx := ctx) (by prove_fits!) sam hs (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      skip)))
  all_goals (try rw [laze_may_may_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/laze-may/$/^0/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, mayGo_mk, I2_toNoun_mk, formula63, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/laze-may/$/^0/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, mayGo_mk, I2_toNoun_mk, formula63, slotLit] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/need-inter2».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (rollT_link lib (pn := fun (p : I2 × I2) => (C (p.1).toNoun (p.2).toNoun)) (toN := fun s : NeedOrd => s.toNoun) (f := fun (p : I2 × I2) (s : NeedOrd) => mayStep (p.1) (p.2) s)) (first | assumption | rfl | (intro p hp s gul tr; exact «s6/laze-may/$/^0/$/^0».link lib (p.1) (p.2) (s) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by prove_fits!) _ _ _ (by prove_fits_door) rfl rfl rfl gul tr) | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, flag, HoonSet.toNoun_empty]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, mayGo_mk, I2_toNoun_mk, formula63, slotLit]) <;> try link_simp [«s6/laze-may/$/^0/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, mayGo_mk, I2_toNoun_mk, formula63, slotLit]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, mayGo_mk, I2_toNoun_mk, formula63, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, mayGo_mk, I2_toNoun_mk, formula63, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
