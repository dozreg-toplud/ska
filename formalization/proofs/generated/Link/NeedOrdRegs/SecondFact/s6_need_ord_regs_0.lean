import proofs.generated.Link.NeedOrdRegs.SecondFact.Common

/-
Table `NeedOrdRegs`, arm `s6/need-ord-regs/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/need-ord-regs/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev need_ord_regs_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/need-ord-regs/$/^0/$».row.k

theorem need_ord_regs_trap_formula : store.env «s6/need-ord-regs/$/^0/$».row.f = formula0 := bell0_formula

theorem need_ord_regs_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-regs/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/need-ord-regs/$/^0/$».nomm := need_ord_regs_trap_formula ▸ «s6/need-ord-regs/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+need-ord-regs`** (generated), in the call form: on its subject with the variables
`n max acc` any nouns that are their encodings, where the model `ordRegs` returns, the Nock of the pill returns its value. -/
theorem «s6/need-ord-regs/$/^0».link (lib : Lib) {ctx : Noun} (n : NeedOrd) (acc : Nat) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (x_n x_max x_acc : Noun),
      fits store need_ord_regs_trap_context ctx →
      x_n = n.toNoun → x_max = (A 6) → x_acc = (A acc) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C x_acc (C formula1 (C (C x_n x_max) ctx)))) formula0
        = some (Tone.zero (A (ordRegs 6 n acc))) := by
  link_no_info (
  fun_induction ordRegs 6 n acc <;> intro x_n x_max x_acc hctx hx_n hx_max hx_acc gul tr <;> subst hx_n hx_max hx_acc
  all_goals (try rw [need_ord_regs_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/need-ord-regs/$/^0/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula13, gth_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/need-ord-regs/$/^0/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula13, gth_link, slotLit] | (rw [row6_runs_nomm lib _ _ (by prove_fits)]) | (rw [row7_runs_nomm lib _ _ (by prove_fits)]) | (rw [row8_runs_nomm lib _ _ (by prove_fits)]) | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row10_runs_nomm lib _ _ (by prove_fits)]) | (rw [row11_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula13, gth_link, slotLit]) <;> try link_simp [«s6/need-ord-regs/$/^0/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula13, gth_link, slotLit]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula13, gth_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula13, gth_link, slotLit]))
  all_goals (try grind)
  )

end Gen.NeedOrdRegs
end Link
end Formalization
