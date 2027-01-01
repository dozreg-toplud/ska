import proofs.generated.Link.Inter.SecondFact.Common

/-
Table `Inter`, arm `s6/inter2-fix-round/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/inter2-fix-round/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev inter2_fix_round_kids_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s6/inter2-fix-round/$/^0/$/^0/$».row.k

theorem inter2_fix_round_kids_formula : store.env «s6/inter2-fix-round/$/^0/$/^0/$».row.f = formula21 := bell21_formula

theorem inter2_fix_round_kids_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-fix-round/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula21 = nommG lib gul t x «s6/inter2-fix-round/$/^0/$/^0/$».nomm := inter2_fix_round_kids_formula ▸ «s6/inter2-fix-round/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `kids` of `+inter2-fix-round`** (generated), in the call form: on its subject with the variables
`y n par less` any nouns that are their encodings, where the model `kidPair` returns, the Nock of the pill returns its value. -/
theorem «s6/inter2-fix-round/$/^0/$/^0».link (lib : Lib) {ctx tf gf pv : Noun} (y : I2) (n : I2) (par : NeedOrd) (less : Lore) (h_y : ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C tf (C par.toNoun (C gf (C (C y.toNoun less.toNoun) ctx)))) tf = some (Tone.zero (fixRound less y par).toNoun)) (h_n : ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C tf (C par.toNoun (C gf (C (C n.toNoun less.toNoun) ctx)))) tf = some (Tone.zero (fixRound less n par).toNoun)) (hk_tf : fits store (Knowledge.slotP store [true, true, false] «s6/inter2-fix-round/$/^0/$/^0/$».row.k) tf) (hk_gf : fits store (Knowledge.slotP store [true, true, true, true, false] «s6/inter2-fix-round/$/^0/$/^0/$».row.k) gf) :
    ∀ (x_y x_n x_par x_less : Noun),
      fits store inter2_fix_round_kids_context ctx →
      x_y = y.toNoun → x_n = n.toNoun → x_par = par.toNoun → x_less = less.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C (C x_y x_n) (C tf (C x_par (C gf (C (C pv x_less) ctx)))))) formula21
        = some (Tone.zero (C (kidPair less par y n).1.toNoun (kidPair less par y n).2.toNoun)) := by
  link_no_info (
  intro x_y x_n x_par x_less hctx hx_y hx_n hx_par hx_less gul tr; subst hx_y hx_n hx_par hx_less; unfold kidPair
  all_goals (
    have htf : tf = formula23 := by first | exact hk_tf | exact cast (by kernel_rfl) hk_tf
    have hgf : gf = formula24 := by first | exact hk_gf | exact cast (by kernel_rfl) hk_gf
    subst htf hgf)
  all_goals (try rw [inter2_fix_round_kids_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inter2-fix-round/$/^0/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, kidPair])
  link_rounds 40 (any_goals (first | link_simp [«s6/inter2-fix-round/$/^0/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, kidPair] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, kidPair]) <;> try link_simp [«s6/inter2-fix-round/$/^0/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, kidPair]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, kidPair])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, kidPair]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
