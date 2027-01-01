import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_axes_0

/-
Table `SoftEmit`, arm `s6/comp/$/soft-axes/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-axes/$` knows of the context of its gate. -/
noncomputable abbrev soft_axes_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-axes/$».row.k

theorem soft_axes_formula : store.env «s6/comp/$/soft-axes/$».row.f = formula19 := bell19_formula

theorem soft_axes_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$».row.k x) :
    minkR lib gul t x formula19 = nommG lib gul t x «s6/comp/$/soft-axes/$».nomm := soft_axes_formula ▸ «s6/comp/$/soft-axes/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-axes`** (generated): on the gate with the sample `[ned]`, the Nock of the pill is `softAxes`. -/
theorem «s6/comp/$/soft-axes».link (lib : Lib) {ctx : Noun} (hctx : fits store soft_axes_context ctx) (ned : Need) (hl1 : slot? 2097151 ctx = some Pill.layer1) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ r, softAxes ned 1 [] = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula19 (C (needNoun ned) ctx)) formula19 = some (Tone.zero (HoonMap.toNoun A (alMap r))) := by
  link_no_info (
  intro r he gul tr; have h := «s6/comp/$/soft-axes/$/^0».link lib (ctx := ctx) ned [] 1 hl1 hl2 (by decide) r _ (A 0) _ (by prove_fits) he rfl alMap_nil.symm rfl gul tr; intros
  all_goals (try rw [soft_axes_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-axes/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-axes/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, slotLit] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/comp/$/soft-axes/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, nock_exec, *]; done) | (first | omega | (apply Hoon.pegF_pos <;> omega) | (exact Nat.pos_iff_ne_zero.mp (Hoon.pegF_pos _ (by omega) _ (by omega)))))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, slotLit]) <;> try link_simp [«s6/comp/$/soft-axes/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, alMap_cons, alMap_nil, slotLit]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
