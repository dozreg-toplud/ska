import proofs.generated.Link.WalkKern.SecondFact.Common
import proofs.generated.Link.WalkKern.SecondFact.s6_comp_kern_need_0

/-
Table `WalkKern`, arm `s6/comp/$/kern-need/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WalkKern
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/kern-need/$` knows of the context of its gate. -/
noncomputable abbrev kern_need_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/kern-need/$».row.k

theorem kern_need_formula : store.env «s6/comp/$/kern-need/$».row.f = formula27 := bell27_formula

theorem kern_need_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$».row.k x) :
    minkR lib gul t x formula27 = nommG lib gul t x «s6/comp/$/kern-need/$».nomm := kern_need_formula ▸ «s6/comp/$/kern-need/$».runs_nomm lib gul t hx

/-- **The second fact of `+kern-need`** (generated): on the gate with the sample `[src ned]`, the Nock of the pill is `kernLoop`. -/
theorem «s6/comp/$/kern-need».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store kern_need_context (C bat (C (genNoun g fr) pay))) (src : Nat) (ned : Need) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) :
    ∀ r, kernLoop src ned [] g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula27 (C (C (A src) (needNoun ned)) (C bat (C (genNoun g fr) pay)))) formula27
      = some (Tone.zero (C (listNoun Pole.toNoun r.1) (genNoun r.2 fr))) := by
  link_no_info (
  intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [kern_need_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/kern-need/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row126/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula33_fold, formula51_fold, formula53_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/kern-need/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row126/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula33_fold, formula51_fold, formula53_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row94_runs_nomm lib _ _ (by prove_fits)]) | (rw [row96_runs_nomm lib _ _ (by prove_fits)]) | (rw [row109_runs_nomm lib _ _ (by prove_fits)]) | (rw [row112_runs_nomm lib _ _ (by prove_fits)]) | (rw [row113_runs_nomm lib _ _ (by prove_fits)]) | (rw [row117_runs_nomm lib _ _ (by prove_fits)]) | (rw [row119_runs_nomm lib _ _ (by prove_fits)]) | (rw [row126_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/kern-need/$/^0».link lib _ _ _ (by first | assumption | (simp [nock_exec, *]; done)) _ _ _ _ _ (by prove_fits_door) (by first | rfl | assumption) (by assumption) (by first | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done)) (by first | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done)) (by first | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))]) | (rw [kernLoop_eq] at *) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/kern-need/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row126/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula33_fold, formula51_fold, formula53_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/kern-need».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {src : Nat} {ned : Need} {r : (List Pole) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store kern_need_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2)
    (he : kernLoop src ned [] g = some r) (hx : x = (C (A src) (needNoun ned))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula27 (C x (C bat (C (genNoun g fr) pay)))) formula27 = some (Tone.zero (C (listNoun Pole.toNoun r.1) (genNoun r.2 fr))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/kern-need».link lib g hctx src ned hrun hl2 r he gul tr
  )

end Gen.WalkKern
end Link
end Formalization
