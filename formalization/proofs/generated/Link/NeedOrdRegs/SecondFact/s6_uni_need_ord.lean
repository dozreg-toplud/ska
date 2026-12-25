import proofs.generated.Link.NeedOrdRegs.SecondFact.Common

/-
Table `NeedOrdRegs`, arm `s6/uni-need-ord/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.NeedOrdRegs
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/uni-need-ord/$` knows of the context of its gate. -/
noncomputable abbrev uni_need_ord_context : Knowledge := Knowledge.slotP store [true, true] «s6/uni-need-ord/$».row.k

theorem uni_need_ord_formula : store.env «s6/uni-need-ord/$».row.f = formula2 := bell2_formula

theorem uni_need_ord_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/uni-need-ord/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s6/uni-need-ord/$».nomm := uni_need_ord_formula ▸ «s6/uni-need-ord/$».runs_nomm lib gul t hx

/-- **The second fact of `+uni-need-ord`** (generated): on the gate with the sample `[a b]`, the Nock of the pill is `uniOrd`. -/
theorem «s6/uni-need-ord».link (lib : Lib) {ctx : Noun} (hctx : fits store uni_need_ord_context ctx) (a : NeedOrd) (b : NeedOrd) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C a.toNoun b.toNoun) ctx)) formula2
      = some (Tone.zero (uniOrd a b).toNoun) := by
  link_no_info (
  fun_induction uniOrd a b <;> intros
  all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth])
  all_goals (try rw [uni_need_ord_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/uni-need-ord/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth])
  link_rounds 40 (any_goals (first | link_simp [«s6/uni-need-ord/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth] | (rw [row6_runs_nomm lib _ _ (by prove_fits)]) | (rw [row7_runs_nomm lib _ _ (by prove_fits)]) | (rw [row8_runs_nomm lib _ _ (by prove_fits)]) | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row10_runs_nomm lib _ _ (by prove_fits)]) | (rw [row11_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth]) <;> try link_simp [«s6/uni-need-ord/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth]) | link_context | (rw [uni_need_ord_runs_nomm lib _ _ (by prove_fits)]) | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth]))
  all_goals (try grind)
  )

end Gen.NeedOrdRegs
end Link
end Formalization
