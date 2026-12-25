import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_ways_to_inter1

/-
Table `Inter`, arm `s6/laze-to-inter1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/laze-to-inter1/$` knows of the context of its gate. -/
noncomputable abbrev laze_to_inter1_context : Knowledge := Knowledge.slotP store [true, true] «s6/laze-to-inter1/$».row.k

theorem laze_to_inter1_formula : store.env «s6/laze-to-inter1/$».row.f = formula14 := bell14_formula

theorem laze_to_inter1_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/laze-to-inter1/$».row.k x) :
    minkR lib gul t x formula14 = nommG lib gul t x «s6/laze-to-inter1/$».nomm := laze_to_inter1_formula ▸ «s6/laze-to-inter1/$».runs_nomm lib gul t hx

/-- **The second fact of `+laze-to-inter1`** (generated): on the gate with the sample `[laz]`, the Nock of the pill is `lazeToI1`. -/
theorem «s6/laze-to-inter1».link (lib : Lib) {ctx : Noun} (hctx : fits store laze_to_inter1_context ctx) (laz : Laze S) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ r, lazeToI1 laz = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (lazeNoun laz) ctx)) formula14 = some (Tone.zero (inter1Noun r)) := by
  link_no_info (
  have h_turn := lazeWay_gate (S := S)
  have h_ways := ways_triples (fun sur ents r he gul tr => «s6/ways-to-inter1».link lib (ctx := ctx) (by prove_fits) sur ents hl2 r he gul tr)
  intro r he gul tr; obtain ⟨⟨ned, lok⟩, ents⟩ := laz; have h := fun gul tr => h_ways ned lok (ents.map lazeWayEnt) r gul tr he; clear he h_ways; intros
  all_goals (try rw [laze_to_inter1_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/laze-to-inter1/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, lazeNoun_mk, lazeEntNoun_mk, sureONoun_mk, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, inter1Noun, inter1Forks, listNoun_lazeWay, formula57, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/laze-to-inter1/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, lazeNoun_mk, lazeEntNoun_mk, sureONoun_mk, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, inter1Noun, inter1Forks, listNoun_lazeWay, formula57, slotLit] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/ways-to-inter1».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, lazeNoun_mk, lazeEntNoun_mk, sureONoun_mk, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, inter1Noun, inter1Forks, listNoun_lazeWay, formula57, slotLit]) <;> try link_simp [«s6/laze-to-inter1/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, HoonSet.toNoun_empty, lazeNoun_mk, lazeEntNoun_mk, sureONoun_mk, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, inter1Noun, inter1Forks, listNoun_lazeWay, formula57, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, lazeNoun_mk, lazeEntNoun_mk, sureONoun_mk, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, inter1Noun, inter1Forks, listNoun_lazeWay, formula57, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, HoonSet.toNoun_empty, lazeNoun_mk, lazeEntNoun_mk, sureONoun_mk, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, inter1Noun, inter1Forks, listNoun_lazeWay, formula57, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonSet.toNoun_empty, lazeNoun_mk, lazeEntNoun_mk, sureONoun_mk, listNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, inter1Noun, inter1Forks, listNoun_lazeWay, formula57, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
