import proofs.generated.Link.WalkKern.SecondFact.Common
import proofs.generated.Link.WalkKern.SecondFact.s6_comp_flatten_need

/-
Table `WalkKern`, arm `s6/comp/$/lax-whole/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/lax-whole/$` knows of the context of its gate. -/
noncomputable abbrev lax_whole_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/lax-whole/$».row.k

theorem lax_whole_formula : store.env «s6/comp/$/lax-whole/$».row.f = formula18 := bell18_formula

theorem lax_whole_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-whole/$».row.k x) :
    minkR lib gul t x formula18 = nommG lib gul t x «s6/comp/$/lax-whole/$».nomm := lax_whole_formula ▸ «s6/comp/$/lax-whole/$».runs_nomm lib gul t hx

/-- **The second fact of `+lax-whole`** (generated): on the gate with the sample `[src ned]`, the Nock of the pill is `laxWholeOps`. -/
theorem «s6/comp/$/lax-whole».link (lib : Lib) {ctx : Noun} (hctx : fits store lax_whole_context ctx) (src g r : Nat) (h t : Need) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula18 (C (C (A src) (needNoun (Need.lax g r h t))) ctx)) formula18
      = some (Tone.zero (listNoun Pole.toNoun (laxWholeOps src g r h t))) := by
  link_no_info (
  (try (
    have h_flatten_need : ∀ (ned : Need) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula17 (C (needNoun ned) ctx)) formula17
            = some (Tone.zero (listNoun A (flattenNeed ned))) :=
        fun ned gul tr => «s6/comp/$/flatten-need».link lib (ctx := ctx) (by prove_fits!) ned (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  unfold laxWholeOps; intros
  all_goals (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, listNoun_map, listNoun_map_append, Pole.toNoun, Tag.mov, Tag.imm, formula82, weld_link, formula83, slotLit])
  all_goals (try rw [lax_whole_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/lax-whole/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, listNoun_map, listNoun_map_append, Pole.toNoun, Tag.mov, Tag.imm, formula82, weld_link, formula83, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/lax-whole/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, listNoun_map, listNoun_map_append, Pole.toNoun, Tag.mov, Tag.imm, formula82, weld_link, formula83, slotLit] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row94_runs_nomm lib _ _ (by prove_fits)]) | (rw [row96_runs_nomm lib _ _ (by prove_fits)]) | (rw [row109_runs_nomm lib _ _ (by prove_fits)]) | (rw [row112_runs_nomm lib _ _ (by prove_fits)]) | (rw [row113_runs_nomm lib _ _ (by prove_fits)]) | (rw [row117_runs_nomm lib _ _ (by prove_fits)]) | (rw [row119_runs_nomm lib _ _ (by prove_fits)]) | (rw [row127_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/comp/$/flatten-need».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, listNoun_map, listNoun_map_append, Pole.toNoun, Tag.mov, Tag.imm, formula82, weld_link, formula83, slotLit]) <;> try link_simp [«s6/comp/$/lax-whole/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row78/».nomm, «row94/».nomm, «row96/».nomm, «row109/».nomm, «row112/».nomm, «row113/».nomm, «row117/».nomm, «row119/».nomm, «row127/».nomm, formula0_fold, formula1_fold, formula78_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula48_fold, formula7_fold, formula43_fold, formula47_fold, formula8_fold, formula46_fold, formula9_fold, formula45_fold, formula10_fold, formula44_fold, formula11_fold, formula42_fold, formula12_fold, formula13_fold, formula14_fold, formula41_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula40_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula49_fold, formula52_fold, formula31_fold, formula33_fold, formula55_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula89_fold, formula113_fold, formula64_fold, formula96_fold, formula109_fold, formula112_fold, formula132_fold, formula8_canon, formula9_canon, formula10_canon, formula11_canon, formula27_fold_nested, formula64_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, listNoun_map, listNoun_map_append, Pole.toNoun, Tag.mov, Tag.imm, formula82, weld_link, formula83, slotLit]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, listNoun_map, listNoun_map_append, Pole.toNoun, Tag.mov, Tag.imm, formula82, weld_link, formula83, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, listNoun_map, listNoun_map_append, Pole.toNoun, Tag.mov, Tag.imm, formula82, weld_link, formula83, slotLit]))
  all_goals (try grind)
  )

end Gen.WalkKern
end Link
end Formalization
