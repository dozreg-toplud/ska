import proofs.generated.Link.ToStraight.SecondFact.Common

/-
Table `ToStraight`, arm `s6/comp/$/to-straight/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/to-straight/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev to_straight_ren_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/comp/$/to-straight/$/^2/$».row.k

theorem to_straight_ren_formula : store.env «s6/comp/$/to-straight/$/^2/$».row.f = formula16 := bell16_formula

theorem to_straight_ren_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^2/$».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «s6/comp/$/to-straight/$/^2/$».nomm := to_straight_ren_formula ▸ «s6/comp/$/to-straight/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `ren` of `+to-straight`** (generated), in the call form: on its subject with the variables
`rg n_in r0` any nouns that are their encodings, where the model `renReg` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/to-straight/$/^2».link (lib : Lib) {ctx run0 : Noun} (rg : Nat) (n_in : Nat) (r0 : Nat) (hl1 : slot? 134217727 ctx = some Pill.layer1) :
    ∀ (x_rg x_n_in x_r0 : Noun),
      fits store to_straight_ren_context ctx →
      x_rg = (A rg) → x_n_in = (A n_in) → x_r0 = (A r0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C x_rg (C run0 (C x_n_in (C x_r0 ctx))))) formula16
        = some (Tone.zero (A (renReg r0 n_in rg))) := by
  link_no_info (
  intro x_rg x_n_in x_r0 hctx hx_rg hx_n_in hx_r0 gul tr; subst hx_rg hx_n_in hx_r0; unfold renReg
  all_goals (try rw [to_straight_ren_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/to-straight/$/^2/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, formula57, add_link, formula58, lth_link, formula59, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/to-straight/$/^2/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, formula57, add_link, formula58, lth_link, formula59, slotLit] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row49_runs_nomm lib _ _ (by prove_fits)]) | (rw [row50_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (sub_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [formula57, add_link, formula58, lth_link, formula59, slotLit]) <;> try link_simp [«s6/comp/$/to-straight/$/^2/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, formula57, add_link, formula58, lth_link, formula59, slotLit]) | link_context | link_split_if | (link_stuck [formula57, add_link, formula58, lth_link, formula59, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [formula57, add_link, formula58, lth_link, formula59, slotLit]))
  all_goals (try grind)
  )

end Gen.ToStraight
end Link
end Formalization
