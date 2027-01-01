import proofs.generated.Link.CoerceLazy.SecondFact.Common

/-
Table `CoerceLazy`, arm `s6/comp/$/coerce-sure/$/^1/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceLazy
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/coerce-sure/$/^1/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev coerce_sure_down_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true] «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.k

theorem coerce_sure_down_formula : store.env «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.f = formula35 := bell35_formula

theorem coerce_sure_down_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x formula35 = nommG lib gul t x «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm := coerce_sure_down_formula ▸ «s6/comp/$/coerce-sure/$/^1/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `down` of `+coerce-sure`** (generated), in the call form: on its subject with the variables
`a up` any nouns that are their encodings, where the model `upDownS` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/coerce-sure/$/^1/$/^0».link (lib : Lib) {ctx bk0 top0 x0 : Noun} (a : Nat) (up : Option (Nat × Nat × Nat)) (hl1 : slot? 134217727 ctx = some Pill.layer1) (h_up : UpOk up) (ha : a ≠ 0) :
    ∀ (x_a x_up : Noun),
      fits store coerce_sure_down_context ctx →
      x_a = (A a) → x_up = (unitNoun (fun x => (C (A x.1) (C (A x.2.1) (A x.2.2)))) up) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula35 (C x_a (C formula37 (C bk0 (C top0 (C x0 (C x_up ctx))))))) formula35
        = some (Tone.zero (unitNoun (fun x => (C (A x.1) (C (A x.2.1) (A x.2.2)))) (upDownS up a))) := by
  link_no_info (
  intro x_a x_up hctx hx_a hx_up gul tr; subst hx_a hx_up; unfold upDownS
  all_goals (
    rcases up with _ | ⟨ur, ux, up0⟩
    rotate_left
    have h_ux : ux ≠ 0 := h_up _ rfl
    rotate_left)
  all_goals (try rw [coerce_sure_down_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, unitNoun_link_none, unitNoun_link_some, formula70, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, unitNoun_link_none, unitNoun_link_some, formula70, slotLit] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row56_runs_nomm lib _ _ (by prove_fits)]) | (rw [row57_runs_nomm lib _ _ (by prove_fits)]) | (rw [row58_runs_nomm lib _ _ (by prove_fits)]) | (rw [row59_runs_nomm lib _ _ (by prove_fits)]) | (rw [row60_runs_nomm lib _ _ (by prove_fits)]) | (rw [row61_runs_nomm lib _ _ (by prove_fits)]) | (rw [row62_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row90_runs_nomm lib _ _ (by prove_fits)]) | (rw [row99_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (peg_link lib) (first | omega | assumption | (simp [nock_exec, *]; done) | (first | assumption | omega))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [unitNoun_link_none, unitNoun_link_some, genNoun_fold, blob_fold]; done) | (first | assumption | omega))) | (link_peek <;> (try link_norm [unitNoun_link_none, unitNoun_link_some, formula70, slotLit]) <;> try link_simp [«s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, unitNoun_link_none, unitNoun_link_some, formula70, slotLit]) | link_context | link_split_if | (link_stuck [unitNoun_link_none, unitNoun_link_some, formula70, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, formula70, slotLit]))
  all_goals (try grind)
  )

end Gen.CoerceLazy
end Link
end Formalization
