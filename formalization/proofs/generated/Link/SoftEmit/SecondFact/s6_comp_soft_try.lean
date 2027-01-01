import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_need_to_ordered
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_flatten_need
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_emit
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_need_ord_alloc_regs
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_mono_try_call

/-
Table `SoftEmit`, arm `s6/comp/$/soft-try/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftEmit
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/soft-try/$` knows of the context of its gate. -/
noncomputable abbrev soft_try_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-try/$».row.k

theorem soft_try_formula : store.env «s6/comp/$/soft-try/$».row.f = formula12 := bell12_formula

theorem soft_try_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-try/$».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «s6/comp/$/soft-try/$».nomm := soft_try_formula ▸ «s6/comp/$/soft-try/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-try`** (generated): on the gate with the sample `[src ned pre f nxt]`, the Nock of the pill is `softTry`. -/
theorem «s6/comp/$/soft-try».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store soft_try_context (C bat (C (genNoun g fr) pay))) (src : Nat) (ned : Need) (pre : Nat) (f : Nat) (nxt : Nat) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) :
    ∀ r, softTry src ned pre f nxt g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C (C (A src) (C (needNoun ned) (C (A pre) (C (A f) (A nxt))))) (C bat (C (genNoun g fr) pay)))) formula12
      = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  (try (
    have h_need_to_ordered : ∀ (g' : Gen (TreapMap Hoon.mugF)) (ned : Need), g'.drop = false → ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula4 (C (needNoun ned) (C bat (C (genNoun g' fr) pay)))) formula4 = some (Tone.zero (needToOrd ned).toNoun) :=
        fun g' ned hd gul tr => «s6/need-to-ordered».link lib (ctx := (C bat (C (genNoun g' fr) pay))) (by prove_fits_door!) ned  gul tr
    skip))
  (try (
    have h_flatten_need : ∀ (g' : Gen (TreapMap Hoon.mugF)) (ned : Need), g'.drop = false → ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula6 (C (needNoun ned) (C bat (C (genNoun g' fr) pay)))) formula6 = some (Tone.zero (listNoun A (flattenNeed ned))) :=
        fun g' ned hd gul tr => «s6/comp/$/flatten-need».link lib (ctx := (C bat (C (genNoun g' fr) pay))) (by prove_fits_door!) ned (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  unfold softTry; intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [re, monoTryCall, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_try_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-try/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun_some_unit, listNoun_const_unit, snoc_some_link, jmp0, Pole.toNoun, Termin.toNoun, listNoun, Tag.imm, Tag.hop, formula60, snoc_link, formula61, formula62, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-try/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun_some_unit, listNoun_const_unit, snoc_some_link, jmp0, Pole.toNoun, Termin.toNoun, listNoun, Tag.imm, Tag.hop, formula60, snoc_link, formula61, formula62, blob_fold, genNoun_fold] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/emit».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [genNoun_fold, blob_fold]; done))]) | (rw [«s6/comp/$/need-ord-alloc-regs».link_at_call lib (by prove_fits_door) (by first | rfl | assumption)  (by link_call_hyp) (by first | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))]) | (rw [«s6/comp/$/mono-try-call».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/need-to-ordered».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/comp/$/flatten-need».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | link_gen_open | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun_some_unit, listNoun_const_unit, snoc_some_link, jmp0, Pole.toNoun, Termin.toNoun, listNoun, Tag.imm, Tag.hop, formula60, snoc_link, formula61, formula62, blob_fold, genNoun_fold, re, monoTryCall, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-try/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun_some_unit, listNoun_const_unit, snoc_some_link, jmp0, Pole.toNoun, Termin.toNoun, listNoun, Tag.imm, Tag.hop, formula60, snoc_link, formula61, formula62, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun_some_unit, listNoun_const_unit, snoc_some_link, jmp0, Pole.toNoun, Termin.toNoun, listNoun, Tag.imm, Tag.hop, formula60, snoc_link, formula61, formula62, blob_fold, genNoun_fold, re, monoTryCall, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun_some_unit, listNoun_const_unit, snoc_some_link, jmp0, Pole.toNoun, Termin.toNoun, listNoun, Tag.imm, Tag.hop, formula60, snoc_link, formula61, formula62, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/soft-try».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {src : Nat} {ned : Need} {pre : Nat} {f : Nat} {nxt : Nat} {r : (Nat) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store soft_try_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2)
    (he : softTry src ned pre f nxt g = some r) (hx : x = (C (A src) (C (needNoun ned) (C (A pre) (C (A f) (A nxt)))))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula12 (C x (C bat (C (genNoun g fr) pay)))) formula12 = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/soft-try».link lib g hctx src ned pre f nxt hrun hl2 r he gul tr
  )

end Gen.SoftEmit
end Link
end Formalization
