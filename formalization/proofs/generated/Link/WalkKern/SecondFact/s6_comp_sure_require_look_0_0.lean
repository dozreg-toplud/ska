import proofs.generated.Link.WalkKern.SecondFact.Common
import proofs.generated.Link.WalkKern.SecondFact.s6_comp_lax_whole

/-
Table `WalkKern`, arm `s6/comp/$/sure-require-look/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/sure-require-look/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev sure_require_look_look_path_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.k

theorem sure_require_look_look_path_formula : store.env «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.f = formula21 := bell21_formula

theorem sure_require_look_look_path_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula21 = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm := sure_require_look_look_path_formula ▸ «s6/comp/$/sure-require-look/$/^0/$/^0/$».runs_nomm lib gul t hx

instance «s6/comp/$/sure-require-look/$/^0/$/^0».keeps (axe : Nat) (ned : Need) (lop : List Pole) : KeepsDrop (lookPath ned axe lop : CM (TreapMap Hoon.mugF) _) := by
  fun_induction lookPath ned axe lop <;> keeps_drop

/-- **The second fact of the trap `look-path` of `+sure-require-look`** (generated), in the call form: on its subject with the variables `axe ned lop`
any nouns that are their encodings, the Nock of the pill is `lookPath`. -/
theorem «s6/comp/$/sure-require-look/$/^0/$/^0».link (lib : Lib) {bat pay fr sur : Noun} {g1 : Gen (TreapMap Hoon.mugF)} (axe : Nat) (ned : Need) (lop : List Pole) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (h0 : axe ≠ 0) (hg1 : g1.drop = false) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (Need × List Pole) × Gen (TreapMap Hoon.mugF)) (x_axe x_ned x_lop : Noun),
      fits store sure_require_look_look_path_context (C bat (C (genNoun g fr) pay)) → g.drop = false → lookPath ned axe lop g = some rs →
      x_axe = (A axe) → x_ned = (needNoun ned) → x_lop = (listNoun Pole.toNoun lop) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C formula22 (C (C x_axe (C (C x_ned x_lop) (genNoun g1 fr))) (C formula24 (C sur (C bat (C (genNoun g fr) pay))))))) formula21
        = some (Tone.zero (C (C (needNoun rs.1.1) (listNoun Pole.toNoun rs.1.2)) (genNoun rs.2 fr))) := by
  link_no_info (
  fun_induction lookPath ned axe lop <;> intro g rs x_axe x_ned x_lop hctx hrun he hx_axe hx_ned hx_lop gul tr <;> subst hx_axe hx_ned hx_lop
  all_goals (
    have hmp : ∀ a, 2 ≤ a → ¬ mas a = 0 := fun a h => Nat.pos_iff_ne_zero.mp (mas_pos a h)
    have hmas84 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula84 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
        obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
        rw [← Compiler.masF_eq_mas, show formula84 = Pill.mas.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h)
    have hcap85 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula85 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
        rw [← Compiler.capF_eq_cap, show formula85 = Pill.cap.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
    (try (
      have h_lax_whole : ∀ (g' : Gen (TreapMap Hoon.mugF)) (src g r : Nat) (h t : Need), g'.drop = false → ∀ (gul : Noun) (tr : Trace),
            minkR lib gul tr (C formula18 (C (C (A src) (needNoun (Need.lax g r h t))) (C bat (C (genNoun g' fr) pay)))) formula18 = some (Tone.zero (listNoun Pole.toNoun (laxWholeOps src g r h t))) :=
          fun g' src g r h t hd gul tr => «s6/comp/$/lax-whole».link lib (ctx := (C bat (C (genNoun g' fr) pay))) (by prove_fits_door!) src g r h t (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [needNoun, needNoun_wut, Tag.lax, Tag.both, Tag.this, Tag.none] at h_lax_whole)
      skip)))
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [sure_require_look_look_path_runs_nomm lib _ _ (by have hgen1 : fits store (Knowledge.slotP store [true,true,false,true,true] «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.k) (genNoun g1 fr) := (by unfold genNoun; prove_fits_gen); prove_fits)])
  all_goals (try link_simp [«s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula30_fold, formula33_fold, formula52_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula62_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula62_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, split3, wrapN, formula82, weld_link, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula30_fold, formula33_fold, formula52_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula62_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula62_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, split3, wrapN, formula82, weld_link, blob_fold, genNoun_fold] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row94_runs_nomm lib _ _ (by prove_fits)]) | (rw [row96_runs_nomm lib _ _ (by prove_fits)]) | (rw [row109_runs_nomm lib _ _ (by prove_fits)]) | (rw [row112_runs_nomm lib _ _ (by prove_fits)]) | (rw [row113_runs_nomm lib _ _ (by prove_fits)]) | (rw [row117_runs_nomm lib _ _ (by prove_fits)]) | (rw [row119_runs_nomm lib _ _ (by prove_fits)]) | (rw [row127_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := first | omega | (apply hmp; omega)) [hmas84, hcap85, *]) | (link_rw («s6/comp/$/lax-whole».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done) | (first | omega | (apply hmp; omega)))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done) | (first | omega | (apply hmp; omega)))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, split3, wrapN, formula82, weld_link, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula30_fold, formula33_fold, formula52_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula62_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula62_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, split3, wrapN, formula82, weld_link, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, split3, wrapN, formula82, weld_link, blob_fold, genNoun_fold, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, split3, wrapN, formula82, weld_link, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

end Gen.WalkKern
end Link
end Formalization
