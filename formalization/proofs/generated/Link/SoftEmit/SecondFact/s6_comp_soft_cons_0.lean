import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_need_has_none

/-
Table `SoftEmit`, arm `s6/comp/$/soft-cons/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-cons/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev soft_cons_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/comp/$/soft-cons/$/^0/$».row.k

theorem soft_cons_trap_formula : store.env «s6/comp/$/soft-cons/$/^0/$».row.f = formula13 := bell13_formula

theorem soft_cons_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$/^0/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s6/comp/$/soft-cons/$/^0/$».nomm := soft_cons_trap_formula ▸ «s6/comp/$/soft-cons/$/^0/$».runs_nomm lib gul t hx

instance «s6/comp/$/soft-cons/$/^0».keeps (ned : Need) (tops : AxMap) (k : Sock) (axe : Nat) : KeepsDrop (softConsM tops ned axe k : CM (TreapMap Hoon.mugF) _) := by
  fun_induction softConsM tops ned axe k <;> keeps_drop

/-- **The second fact of the trap `trap` of `+soft-cons`** (generated), in the call form: on its subject with the variables `ned tops k axe`
any nouns that are their encodings, the Nock of the pill is `softConsM`. -/
theorem «s6/comp/$/soft-cons/$/^0».link (lib : Lib) {bat pay fr  : Noun} (ned : Need) (tops : AxMap) (k : Sock) (axe : Nat) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (h0 : axe ≠ 0) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (List SoftWalk × List Pole × Nat) × Gen (TreapMap Hoon.mugF)) (x_ned x_tops x_k x_axe : Noun),
      fits store soft_cons_trap_context (C bat (C (genNoun g fr) pay)) → g.drop = false → softConsM tops ned axe k g = some rs →
      x_ned = (needNoun ned) → x_tops = (HoonMap.toNoun A (alMap tops)) → x_k = k.toNoun → x_axe = (A axe) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C x_axe (C formula14 (C (C x_ned (C x_tops x_k)) (C bat (C (genNoun g fr) pay)))))) formula13
        = some (Tone.zero (C (C (listNoun softWalkNoun rs.1.1) (C (listNoun Pole.toNoun rs.1.2.1) (A rs.1.2.2))) (genNoun rs.2 fr))) := by
  link_no_info (
  fun_induction softConsM tops ned axe k <;> intro g rs x_ned x_tops x_k x_axe hctx hrun he hx_ned hx_tops hx_k hx_axe gul tr <;> subst hx_ned hx_tops hx_k hx_axe
  all_goals (
    (try (
      have h_need_has_none : ∀ (g' : Gen (TreapMap Hoon.mugF)) (ned : Need), g'.drop = false → ∀ (gul : Noun) (tr : Trace),
            minkR lib gul tr (C formula5 (C (needNoun ned) (C bat (C (genNoun g' fr) pay)))) formula5 = some (Tone.zero (flag (needHasNone ned))) :=
          fun g' ned hd gul tr => «s6/comp/$/need-has-none».link lib (ctx := (C bat (C (genNoun g' fr) pay))) (by prove_fits_door!) ned  gul tr
      skip)))
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_cons_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-cons/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, softWalkNoun, get_alMap, unitNoun_link_none, unitNoun_link_some, So.hed, So.tel, List.append_assoc, crashM, pole_imm_fold, pole_con_fold, weld_pole1 lib, formula46, formula49, getBy_link, getByT_link, formula51, weld_link, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-cons/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, softWalkNoun, get_alMap, unitNoun_link_none, unitNoun_link_some, So.hed, So.tel, List.append_assoc, crashM, pole_imm_fold, pole_con_fold, weld_pole1 lib, formula46, formula49, getBy_link, getByT_link, formula51, weld_link, blob_fold, genNoun_fold] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (peg_link lib) (first | omega | assumption | (simp [nock_exec, *]; done) | (first | omega | assumption | (apply Hoon.pegF_pos <;> omega) | (exact Nat.pos_iff_ne_zero.mp (Hoon.pegF_pos _ (by omega) _ (by omega)))))) | (link_rw («s6/comp/$/need-has-none».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done) | (first | omega | assumption | (apply Hoon.pegF_pos <;> omega) | (exact Nat.pos_iff_ne_zero.mp (Hoon.pegF_pos _ (by omega) _ (by omega)))))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done) | (first | omega | assumption | (apply Hoon.pegF_pos <;> omega) | (exact Nat.pos_iff_ne_zero.mp (Hoon.pegF_pos _ (by omega) _ (by omega)))))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, softWalkNoun, get_alMap, unitNoun_link_none, unitNoun_link_some, So.hed, So.tel, List.append_assoc, crashM, pole_imm_fold, pole_con_fold, weld_pole1 lib, formula46, formula49, getBy_link, getByT_link, formula51, weld_link, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-cons/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, softWalkNoun, get_alMap, unitNoun_link_none, unitNoun_link_some, So.hed, So.tel, List.append_assoc, crashM, pole_imm_fold, pole_con_fold, weld_pole1 lib, formula46, formula49, getBy_link, getByT_link, formula51, weld_link, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, softWalkNoun, get_alMap, unitNoun_link_none, unitNoun_link_some, So.hed, So.tel, List.append_assoc, crashM, pole_imm_fold, pole_con_fold, weld_pole1 lib, formula46, formula49, getBy_link, getByT_link, formula51, weld_link, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, softWalkNoun, get_alMap, unitNoun_link_none, unitNoun_link_some, So.hed, So.tel, List.append_assoc, crashM, pole_imm_fold, pole_con_fold, weld_pole1 lib, formula46, formula49, getBy_link, getByT_link, formula51, weld_link, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
