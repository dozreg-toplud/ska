import proofs.generated.Link.NeedOrdRegs.SecondFact.Common
import proofs.generated.Link.NeedOrdRegs.SecondFact.s6_need_ord_regs_0

/-
Table `NeedOrdRegs`, arm `s6/need-ord-regs/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/need-ord-regs/$` knows of the context of its gate. -/
noncomputable abbrev need_ord_regs_context : Knowledge := Knowledge.slotP store [true, true] «s6/need-ord-regs/$».row.k

theorem need_ord_regs_formula : store.env «s6/need-ord-regs/$».row.f = formula1 := bell1_formula

theorem need_ord_regs_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-regs/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s6/need-ord-regs/$».nomm := need_ord_regs_formula ▸ «s6/need-ord-regs/$».runs_nomm lib gul t hx

/-- **The second fact of `+need-ord-regs`** (generated): on the gate with the sample `[n max]`, the Nock of the pill is `ordRegs`. -/
theorem «s6/need-ord-regs».link (lib : Lib) {ctx : Noun} (hctx : fits store need_ord_regs_context ctx) (n : NeedOrd) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C n.toNoun (A 6)) ctx)) formula1
      = some (Tone.zero (A (ordRegs 6 n 0))) := by
  link_no_info (
  intros
  all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])
  all_goals (try rw [need_ord_regs_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/need-ord-regs/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/need-ord-regs/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit] | (rw [row6_runs_nomm lib _ _ (by prove_fits)]) | (rw [row7_runs_nomm lib _ _ (by prove_fits)]) | (rw [row8_runs_nomm lib _ _ (by prove_fits)]) | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row10_runs_nomm lib _ _ (by prove_fits)]) | (rw [row11_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/need-ord-regs/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]) <;> try link_simp [«s6/need-ord-regs/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]))
  all_goals (try grind)
  )

end Gen.NeedOrdRegs
end Link
end Formalization
