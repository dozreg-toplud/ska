import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_lax_out
import proofs.generated.Link.Inter.SecondFact.s6_inter1_to_inter2
import proofs.generated.Link.Inter.SecondFact.s6_lazy_to_inter1
import proofs.generated.Link.Inter.SecondFact.s6_inter2_collapse
import proofs.generated.Link.Inter.SecondFact.s6_held_out

/-
Table `Inter`, arm `s6/shape-collapse/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/shape-collapse/$` knows of the context of its gate. -/
noncomputable abbrev shape_collapse_context : Knowledge := Knowledge.slotP store [true, true] «s6/shape-collapse/$».row.k

theorem shape_collapse_formula : store.env «s6/shape-collapse/$».row.f = formula31 := bell31_formula

theorem shape_collapse_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/shape-collapse/$».row.k x) :
    minkR lib gul t x formula31 = nommG lib gul t x «s6/shape-collapse/$».nomm := shape_collapse_formula ▸ «s6/shape-collapse/$».runs_nomm lib gul t hx

/-- **The second fact of `+shape-collapse`** (generated): on the gate with the sample `[laz less fre]`, the Nock of the pill is `shapeColH`. -/
theorem «s6/shape-collapse».link (lib : Lib) {ctx : Noun} (hctx : fits store shape_collapse_context ctx) (laz : Lazy S) (less : Lore) (fre : Cape) (hl2 : slot? 65535 ctx = some Pill.layer2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, shapeColH laz less fre = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula31 (C (C (lazyNoun laz) (C less.toNoun fre.toNoun)) ctx)) formula31 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have h_i12 := fun (intr : I1 S) (less : Cape) (r : I2) (gul : Noun) (tr : Trace) (he : i12 less intr = some r) => «s6/inter1-to-inter2».link lib (ctx := ctx) (by prove_fits) intr less hl2 hl1 r he gul tr
  have h_l2i := fun (laz : Lazy S) (r : I1 S) (gul : Noun) (tr : Trace) (he : l2i laz = some r) => «s6/lazy-to-inter1».link lib (ctx := ctx) (by prove_fits) laz hl2 r he gul tr
  (try (
    have h_lax_out : ∀ (ned : NeedOrd) (w : Bool) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C ned.toNoun (flag w)) ctx)) formula7
            = some (Tone.zero (laxOut w ned).toNoun) :=
        fun ned w gul tr => «s6/lax-out».link lib (ctx := ctx) (by prove_fits!) ned w  gul tr
    (try simp only [consOrd, uniBoth, flag] at h_lax_out)
    skip))
  intro r he gul tr; simp only [shapeColH, shapeColT, shapeCol, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he; obtain ⟨_, ⟨i1, h1, i, h2, o, h3, rfl⟩, h4⟩ := he; have hd := fun gul tr => «s6/held-out».link lib (ctx := ctx) (by prove_fits) _ fre _ h4 gul tr; have hl := fun gul tr => «s6/lax-out».link lib (ctx := ctx) (by prove_fits) (o) true gul tr; simp only [show flag true = A 0 from rfl] at hl; have ha := fun gul tr => h_l2i _ _ gul tr h1; have hb := fun gul tr => h_i12 _ _ _ gul tr h2; have hc := fun gul tr => «s6/inter2-collapse».link lib (ctx := ctx) (by prove_fits) _ _ _ hl1 hl2 _ h3 gul tr; simp only [Lore.toNoun] at hc; clear h1 h2 h3 h4 h_l2i h_i12; intros
  all_goals (try rw [shape_collapse_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/shape-collapse/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/shape-collapse/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, slotLit] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/lax-out».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/inter1-to-inter2».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, nock_exec, *]; done))) | (link_rw («s6/lazy-to-inter1».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/inter2-collapse».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Lore.toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_rw («s6/held-out».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, slotLit]) <;> try link_simp [«s6/shape-collapse/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonSet.toNoun_empty, lazyNoun_mk, lazyEntNoun_mk, sureNoun_eq, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
