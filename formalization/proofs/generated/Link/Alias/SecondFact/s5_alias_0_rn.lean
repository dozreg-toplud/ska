import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/rn/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Alias
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/alias/$/^0/rn/$` knows of the context of its gate. -/
noncomputable abbrev rn_context : Knowledge := Knowledge.slotP store [true, true] «s5/alias/$/^0/rn/$».row.k

theorem rn_formula : store.env «s5/alias/$/^0/rn/$».row.f = formula2 := bell2_formula

theorem rn_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/rn/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s5/alias/$/^0/rn/$».nomm := rn_formula ▸ «s5/alias/$/^0/rn/$».runs_nomm lib gul t hx

/-- **The second fact of `+rn`** (generated): on the gate with the sample `[r]`, the Nock of the pill is `rnT`. -/
theorem «s5/alias/$/^0/rn».link (lib : Lib) {ctx : Noun} (hctx : fits store rn_context ctx) (old : TreapMap Hoon.mugF Nat) (r : Nat) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hold : slot? 26 ctx = some (HoonMap.toNoun A old)) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (A r) ctx)) formula2
      = some (Tone.zero (A (rnT old r))) := by
  link_no_info (
  unfold rnT; intros
  all_goals (try link_norm [rnT, formula35, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])
  all_goals (try rw [rn_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/rn/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, rnT, formula35, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/rn/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, rnT, formula35, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit] | (rw [row23_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [rnT, formula35, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) <;> try link_simp [«s5/alias/$/^0/rn/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, rnT, formula35, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) | link_context | link_split_if | (link_stuck [rnT, formula35, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [rnT, formula35, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
