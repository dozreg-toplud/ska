import proofs.generated.Link.Inter.SecondFact.Common

/-
Table `Inter`, arm `s6/comp/$/need-ord-alloc-regs/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/need-ord-alloc-regs/$` knows of the context of its gate. -/
noncomputable abbrev need_ord_alloc_regs_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/need-ord-alloc-regs/$».row.k

theorem need_ord_alloc_regs_formula : store.env «s6/comp/$/need-ord-alloc-regs/$».row.f = formula30 := bell30_formula

theorem need_ord_alloc_regs_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-ord-alloc-regs/$».row.k x) :
    minkR lib gul t x formula30 = nommG lib gul t x «s6/comp/$/need-ord-alloc-regs/$».nomm := need_ord_alloc_regs_formula ▸ «s6/comp/$/need-ord-alloc-regs/$».runs_nomm lib gul t hx

instance «s6/comp/$/need-ord-alloc-regs».keeps (ord : NeedOrd) : KeepsDrop (needOrdAllocRegs ord : CM (TreapMap Hoon.mugF) _) := by
  fun_induction needOrdAllocRegs (Map := TreapMap Hoon.mugF) ord <;> keeps_drop

/-- **The second fact of `+need-ord-alloc-regs`** (generated): on the gate with the sample `[ord]`, the Nock of the pill is `needOrdAllocRegs`. -/
theorem «s6/comp/$/need-ord-alloc-regs».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store need_ord_alloc_regs_context (C bat (C (genNoun g fr) pay))) (ord : NeedOrd) (hrun : g.drop = false) :
    ∀ r, needOrdAllocRegs ord g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula30 (C ord.toNoun (C bat (C (genNoun g fr) pay)))) formula30
      = some (Tone.zero (C (needNoun r.1) (genNoun r.2 fr))) := by
  link_no_info (
  revert g
  fun_induction needOrdAllocRegs (Map := TreapMap Hoon.mugF) ord <;> intro g hctx hrun <;> intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [re, crashM, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [need_ord_alloc_regs_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/need-ord-alloc-regs/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/need-ord-alloc-regs/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, blob_fold, genNoun_fold] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, blob_fold, genNoun_fold, re, crashM, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/need-ord-alloc-regs/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, blob_fold, genNoun_fold, re, crashM, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/need-ord-alloc-regs».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {ord : NeedOrd} {r : (Need) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store need_ord_alloc_regs_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false)
    (he : needOrdAllocRegs ord g = some r) (hx : x = ord.toNoun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula30 (C x (C bat (C (genNoun g fr) pay)))) formula30 = some (Tone.zero (C (needNoun r.1) (genNoun r.2 fr))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/need-ord-alloc-regs».link lib g hctx ord hrun  r he gul tr
  )

end Gen.Inter
end Link
end Formalization
