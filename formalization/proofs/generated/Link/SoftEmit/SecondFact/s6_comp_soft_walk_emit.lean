import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_need_has_none
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_emit

/-
Table `SoftEmit`, arm `s6/comp/$/soft-walk-emit/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-walk-emit/$` knows of the context of its gate. -/
noncomputable abbrev soft_walk_emit_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-walk-emit/$».row.k

theorem soft_walk_emit_formula : store.env «s6/comp/$/soft-walk-emit/$».row.f = formula15 := bell15_formula

theorem soft_walk_emit_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-walk-emit/$».row.k x) :
    minkR lib gul t x formula15 = nommG lib gul t x «s6/comp/$/soft-walk-emit/$».nomm := soft_walk_emit_formula ▸ «s6/comp/$/soft-walk-emit/$».runs_nomm lib gul t hx

instance «s6/comp/$/soft-walk-emit».keeps (src : Nat) (ned : Need) (k : Sock) (res nxt : Nat) : KeepsDrop (softWalkM src ned k res nxt : CM (TreapMap Hoon.mugF) _) := by
  fun_induction softWalkM (Map := TreapMap Hoon.mugF) src ned k res nxt <;> keeps_drop

/-- **The second fact of `+soft-walk-emit`** (generated): on the gate with the sample `[soft_walk nxt]`, the Nock of the pill is `softWalkM`. -/
theorem «s6/comp/$/soft-walk-emit».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store soft_walk_emit_context (C bat (C (genNoun g fr) pay))) (src : Nat) (ned : Need) (k : Sock) (res nxt : Nat) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ r, softWalkM src ned k res nxt g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula15 (C (C (softWalkNoun (src, ned, k, res)) (A nxt)) (C bat (C (genNoun g fr) pay)))) formula15
      = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  have h_nhn_none : ∀ (g' : Gen (TreapMap Hoon.mugF)), g'.drop = false → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (A 1701736302) (A 0)) (C bat (C (genNoun g' fr) pay)))) formula5 = some (Tone.zero (flag (needHasNone Need.none))) := fun g' hd gul tr => «s6/comp/$/need-has-none».link lib (ctx := (C bat (C (genNoun g' fr) pay))) (by prove_fits_door!) Need.none gul tr
  have h_nhn_pair : ∀ (g' : Gen (TreapMap Hoon.mugF)) (p q : Need), g'.drop = false → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (needNoun p) (needNoun q)) (C bat (C (genNoun g' fr) pay)))) formula5 = some (Tone.zero (flag (needHasNone (Need.pair p q)))) := fun g' p q hd gul tr => «s6/comp/$/need-has-none».link lib (ctx := (C bat (C (genNoun g' fr) pay))) (by prove_fits_door!) (Need.pair p q) gul tr
  (try (
    have h_need_has_none : ∀ (g' : Gen (TreapMap Hoon.mugF)) (ned : Need), g'.drop = false → ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula5 (C (needNoun ned) (C bat (C (genNoun g' fr) pay)))) formula5 = some (Tone.zero (flag (needHasNone ned))) :=
        fun g' ned hd gul tr => «s6/comp/$/need-has-none».link lib (ctx := (C bat (C (genNoun g' fr) pay))) (by prove_fits_door!) ned  gul tr
    skip))
  revert g
  fun_induction softWalkM (Map := TreapMap Hoon.mugF) src ned k res nxt <;> intro g hctx hrun <;> intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [↓re_if, iteHyp, dropHyp, ↓dropMdata, telN_walk, hedN_walk, re, crashM, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_walk_emit_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-walk-emit/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, softWalkNoun, Sock.toNoun_void, Sock.toNoun_mk, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, ↓telSoR_fold, ↓hedSoR_fold, ↓half_hed_fold, ↓half_tal_fold, telSoR_val, hedSoR_val, halfK_hed, halfK_tal, So.hed, So.tel, jmp0, Pole.toNoun, Termin.toNoun, listNoun, crashM, Tag.imm, Tag.con, Tag.hed, Tag.tal, Tag.hop, Tag.clq, formula51, weld_link, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-walk-emit/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, softWalkNoun, Sock.toNoun_void, Sock.toNoun_mk, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, ↓telSoR_fold, ↓hedSoR_fold, ↓half_hed_fold, ↓half_tal_fold, telSoR_val, hedSoR_val, halfK_hed, halfK_tal, So.hed, So.tel, jmp0, Pole.toNoun, Termin.toNoun, listNoun, crashM, Tag.imm, Tag.con, Tag.hed, Tag.tal, Tag.hop, Tag.clq, formula51, weld_link, blob_fold, genNoun_fold] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/emit».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [genNoun_fold, blob_fold]; done))]) | (link_rw («s6/comp/$/need-has-none».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [nock_exec, *]; done))) | (rw [h_nhn_none _ (by first | rfl | assumption | (simp [*]; done))]) | (rw [h_nhn_pair _ _ _ (by first | rfl | assumption | (simp [*]; done))]) | (exfalso; revert ‹needHasNone _ = true›; simp [*]; done) | (link_peek <;> (try link_norm [softWalkNoun, Sock.toNoun_void, Sock.toNoun_mk, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, ↓telSoR_fold, ↓hedSoR_fold, ↓half_hed_fold, ↓half_tal_fold, telSoR_val, hedSoR_val, halfK_hed, halfK_tal, So.hed, So.tel, jmp0, Pole.toNoun, Termin.toNoun, listNoun, crashM, Tag.imm, Tag.con, Tag.hed, Tag.tal, Tag.hop, Tag.clq, formula51, weld_link, blob_fold, genNoun_fold, ↓re_if, iteHyp, dropHyp, ↓dropMdata, telN_walk, hedN_walk, re, crashM, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-walk-emit/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, softWalkNoun, Sock.toNoun_void, Sock.toNoun_mk, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, ↓telSoR_fold, ↓hedSoR_fold, ↓half_hed_fold, ↓half_tal_fold, telSoR_val, hedSoR_val, halfK_hed, halfK_tal, So.hed, So.tel, jmp0, Pole.toNoun, Termin.toNoun, listNoun, crashM, Tag.imm, Tag.con, Tag.hed, Tag.tal, Tag.hop, Tag.clq, formula51, weld_link, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [softWalkNoun, Sock.toNoun_void, Sock.toNoun_mk, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, ↓telSoR_fold, ↓hedSoR_fold, ↓half_hed_fold, ↓half_tal_fold, telSoR_val, hedSoR_val, halfK_hed, halfK_tal, So.hed, So.tel, jmp0, Pole.toNoun, Termin.toNoun, listNoun, crashM, Tag.imm, Tag.con, Tag.hed, Tag.tal, Tag.hop, Tag.clq, formula51, weld_link, blob_fold, genNoun_fold, ↓re_if, iteHyp, dropHyp, ↓dropMdata, telN_walk, hedN_walk, re, crashM, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [softWalkNoun, Sock.toNoun_void, Sock.toNoun_mk, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, ↓telSoR_fold, ↓hedSoR_fold, ↓half_hed_fold, ↓half_tal_fold, telSoR_val, hedSoR_val, halfK_hed, halfK_tal, So.hed, So.tel, jmp0, Pole.toNoun, Termin.toNoun, listNoun, crashM, Tag.imm, Tag.con, Tag.hed, Tag.tal, Tag.hop, Tag.clq, formula51, weld_link, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/soft-walk-emit».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {src : Nat} {ned : Need} {k : Sock} {res nxt : Nat} {r : (Nat) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store soft_walk_emit_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1)
    (he : softWalkM src ned k res nxt g = some r) (hx : x = (C (softWalkNoun (src, ned, k, res)) (A nxt))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula15 (C x (C bat (C (genNoun g fr) pay)))) formula15 = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/soft-walk-emit».link lib g hctx src ned k res nxt hrun hl2 hl1 r he gul tr
  )

end Gen.SoftEmit
end Link
end Formalization
