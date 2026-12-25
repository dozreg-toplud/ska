import proofs.generated.Link.ToStraight.SecondFact.Common

/-
Table `ToStraight`, arm `s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev chase_fin_rj_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row.k

theorem chase_fin_rj_formula : store.env «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row.f = formula19 := bell19_formula

theorem chase_fin_rj_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row.k x) :
    minkR lib gul t x formula19 = nommG lib gul t x «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm := chase_fin_rj_formula ▸ «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `rj` of `+chase-fin`** (generated), in the call form: on its subject with the variables
`j` any nouns that are their encodings, where the model `renJmp` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/to-straight/$/^3/chase-fin/$/^0».link (lib : Lib) {ctx fn : Noun} {renS renC : Noun} (ren : Nat → Nat) (j : Jmp) (hrenS : slot? 30 ctx = some (C formula16 (C renS renC))) (hl2 : slot? 8589934591 ctx = some Pill.layer2) (hren : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (A a) renC)) formula16 = some (Tone.zero (A (ren a)))) :
    ∀ (x_j : Noun),
      fits store chase_fin_rj_context ctx →
      x_j = j.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula19 (C x_j (C formula20 (C fn ctx)))) formula19
        = some (Tone.zero (renJmp ren j).toNoun) := by
  link_no_info (
  intro x_j hctx hx_j gul tr; subst hx_j; unfold renJmp
  all_goals (try rw [chase_fin_rj_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, Jmp.toNoun_mk, formula62, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, Jmp.toNoun_mk, formula62, slotLit] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row49_runs_nomm lib _ _ (by prove_fits)]) | (rw [row50_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Jmp.toNoun_mk, genNoun_fold, blob_fold]; done))) | (link_rw (turnT_link lib (unitNoun A) (unitNoun A) (Option.map ren)) (first | rfl | assumption | (intro x _ gul tr; exact liftGate_link lib A A ren rfl (fun y _ gul tr => hren y gul tr) gul tr))) | (link_peek <;> (try link_norm [Jmp.toNoun_mk, formula62, slotLit]) <;> try link_simp [«s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, Jmp.toNoun_mk, formula62, slotLit]) | link_context | link_split_if | (link_stuck [Jmp.toNoun_mk, formula62, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, formula62, slotLit]))
  all_goals (try grind)
  )

end Gen.ToStraight
end Link
end Formalization
