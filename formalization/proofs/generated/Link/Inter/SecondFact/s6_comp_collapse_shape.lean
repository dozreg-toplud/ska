import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_shape_collapse
import proofs.generated.Link.Inter.SecondFact.s6_comp_need_ord_alloc_regs

/-
Table `Inter`, arm `s6/comp/$/collapse-shape/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/collapse-shape/$` knows of the context of its gate. -/
noncomputable abbrev collapse_shape_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/collapse-shape/$».row.k

theorem collapse_shape_formula : store.env «s6/comp/$/collapse-shape/$».row.f = formula33 := bell33_formula

theorem collapse_shape_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/collapse-shape/$».row.k x) :
    minkR lib gul t x formula33 = nommG lib gul t x «s6/comp/$/collapse-shape/$».nomm := collapse_shape_formula ▸ «s6/comp/$/collapse-shape/$».runs_nomm lib gul t hx

/-- **The second fact of `+collapse-shape`** (generated): on the gate with the sample `[nex less fre]`, the Nock of the pill is `collapseShapeS`. -/
theorem «s6/comp/$/collapse-shape».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store collapse_shape_context (C bat (C (genNoun g fr) pay))) (nex : NextL S) (less : Lore) (fre : Cape) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ r, collapseShapeS nex less fre g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula33 (C (C (nextNoun nex) (C less.toNoun fre.toNoun)) (C bat (C (genNoun g fr) pay)))) formula33
      = some (Tone.zero (C (C (needNoun r.1.1) (C (lazyNoun r.1.2.1) (A r.1.2.2))) (genNoun r.2 fr))) := by
  link_no_info (
  have h_part : ∀ c, slot? 7 pay = some c → fits store shape_collapse_context c ∧ slot? 65535 c = some Pill.layer2 ∧ slot? 131071 c = some Pill.layer1 := by
    intro c hc
    obtain ⟨c', hc', hd⟩ := slot_some_of_fits (mkStore_ok _) (ax := 31) (by rfl) (by rfl) hctx
    rcases pay with _ | ⟨a, _ | ⟨b, c0⟩⟩
    · simp [nock_exec] at hc
    · simp [nock_exec] at hc
    · simp [nock_exec] at hc hc' hl1 hl2
      subst hc; subst hc'
      exact ⟨by prove_fits, by simpa [nock_exec] using hl2, by simpa [nock_exec] using hl1⟩
  have h_shape := fun (c : Noun) (hc : slot? 7 pay = some c) (laz : Lazy S) (less : Lore) (fre : Cape) (r : NeedOrd) (gul : Noun) (tr : Trace) (he : shapeColH laz less fre = some r) => «s6/shape-collapse».link lib (ctx := c) (h_part c hc).1 laz less fre (h_part c hc).2.1 (h_part c hc).2.2 r he gul tr
  have h_alloc := fun (ord : NeedOrd) (nd : Need) (g2 : Gen (TreapMap Hoon.mugF)) (gul : Noun) (tr : Trace) (he : needOrdAllocRegs ord g = some (nd, g2)) => «s6/comp/$/need-ord-alloc-regs».link lib (bat := bat) (pay := pay) (fr := fr) g (by prove_fits_door) ord hrun (nd, g2) he gul tr
  intro r he gul tr; obtain ⟨laz, ⟨args, th⟩⟩ := nex; by_cases ha : args = [] <;> simp only [collapseShapeS, ha, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false, reduceCtorEq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he; obtain ⟨o, h1, ⟨nf, g2⟩, h2, rfl⟩ := he; subst ha; have a1 := fun c hc gul tr => h_shape c hc laz less fre o gul tr h1; have a2 := fun gul tr => h_alloc o nf g2 gul tr h2; clear h_shape h_alloc h_part h1 h2; simp only [Lore.toNoun] at a1; intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [collapse_shape_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/collapse-shape/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, nextNoun_mk, lazyNoun_mk, sureNoun_eq, listNoun, Tag.next, Jmp.toNoun_mk, needNoun, Tag.none, Lore.toNoun, Cape.toNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.this, Tag.both, Tag.lax, lazyEntNoun_mk, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/collapse-shape/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, nextNoun_mk, lazyNoun_mk, sureNoun_eq, listNoun, Tag.next, Jmp.toNoun_mk, needNoun, Tag.none, Lore.toNoun, Cape.toNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.this, Tag.both, Tag.lax, lazyEntNoun_mk, blob_fold, genNoun_fold] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/need-ord-alloc-regs».link_at_call lib (by prove_fits_door) (by first | rfl | assumption)  (by link_call_hyp) (by first | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))]) | (link_rw («s6/shape-collapse».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [HoonSet.toNoun_empty, nextNoun_mk, lazyNoun_mk, sureNoun_eq, listNoun, Tag.next, Jmp.toNoun_mk, needNoun, Tag.none, Lore.toNoun, Cape.toNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.this, Tag.both, Tag.lax, lazyEntNoun_mk, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/collapse-shape/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, nextNoun_mk, lazyNoun_mk, sureNoun_eq, listNoun, Tag.next, Jmp.toNoun_mk, needNoun, Tag.none, Lore.toNoun, Cape.toNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.this, Tag.both, Tag.lax, lazyEntNoun_mk, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [HoonSet.toNoun_empty, nextNoun_mk, lazyNoun_mk, sureNoun_eq, listNoun, Tag.next, Jmp.toNoun_mk, needNoun, Tag.none, Lore.toNoun, Cape.toNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.this, Tag.both, Tag.lax, lazyEntNoun_mk, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonSet.toNoun_empty, nextNoun_mk, lazyNoun_mk, sureNoun_eq, listNoun, Tag.next, Jmp.toNoun_mk, needNoun, Tag.none, Lore.toNoun, Cape.toNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.this, Tag.both, Tag.lax, lazyEntNoun_mk, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/collapse-shape».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {nex : NextL S} {less : Lore} {fre : Cape} {r : (Need × Lazy S × Nat) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store collapse_shape_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1)
    (he : collapseShapeS nex less fre g = some r) (hx : x = (C (nextNoun nex) (C less.toNoun fre.toNoun))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula33 (C x (C bat (C (genNoun g fr) pay)))) formula33 = some (Tone.zero (C (C (needNoun r.1.1) (C (lazyNoun r.1.2.1) (A r.1.2.2))) (genNoun r.2 fr))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/collapse-shape».link lib g hctx nex less fre hrun hl2 hl1 r he gul tr
  )

end Gen.Inter
end Link
end Formalization
