import proofs.generated.Link.ToStraight.SecondFact.Common
import proofs.generated.Link.ToStraight.SecondFact.s7_map_regs_1

/-
Table `ToStraight`, arm `s7/map-regs/$/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.ToStraight
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s7/map-regs/$/$` knows of the context of its gate. -/
noncomputable abbrev map_regs_blk_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s7/map-regs/$/$».row.k

theorem map_regs_blk_formula : store.env «s7/map-regs/$/$».row.f = formula18 := bell18_formula

theorem map_regs_blk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/map-regs/$/$».row.k x) :
    minkR lib gul t x formula18 = nommG lib gul t x «s7/map-regs/$/$».nomm := map_regs_blk_formula ▸ «s7/map-regs/$/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `blk` of `+map-regs`** (generated), in the call form: on its subject with the variables
`par body tg l0` any nouns that are their encodings, where the model `renBlob` returns, the Nock of the pill returns its value. -/
theorem «s7/map-regs/$».link (lib : Lib) {ctx obat rb rs rc : Noun} (par : List Nat) (body : List Pole) (u : Nat → Nat) (hf : ∀ (r : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C rb (C (A r) rc)) rb = some (Tone.zero (A (u r)))) (hl2 : slot? 32767 ctx = some Pill.layer2) (hk_obat : fits store (Knowledge.slotP store [true, true, false] «s7/map-regs/$/$».row.k) obat) (hk_rb : fits store (Knowledge.slotP store [true, true, true, false, false] «s7/map-regs/$/$».row.k) rb) (hk_rs : fits store (Knowledge.slotP store [true, true, true, false, true, false] «s7/map-regs/$/$».row.k) rs) (hk_rc : fits store (Knowledge.slotP store [true, true, true, false, true, true] «s7/map-regs/$/$».row.k) rc) :
    ∀ (x_par x_body x_tg x_l0 : Noun),
      fits store map_regs_blk_context ctx →
      x_par = (listNoun A par) → x_body = (listNoun Pole.toNoun body) → x_tg = (A Tag.bom) → x_l0 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula18 (C (C x_par (C x_body (C x_tg x_l0))) (C obat (C (C rb (C rs rc)) ctx)))) formula18
        = some (Tone.zero (renBlob u ⟨par, body, Termin.bom none⟩).toNoun) := by
  link_no_info (
  intro x_par x_body x_tg x_l0 hctx hx_par hx_body hx_tg hx_l0 gul tr; subst hx_par hx_body hx_tg hx_l0; unfold renBlob
  all_goals (
    have hgb : rb = formula16 := (show rb = _ from hk_rb).trans (by kernel_rfl)
    subst hgb)
  all_goals (try rw [map_regs_blk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s7/map-regs/$/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, listNoun, renBlob, renFin, Blob.toNoun, Termin.toNoun_bom, Tag.bom, unitNoun_link_none, formula60, formula61, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s7/map-regs/$/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, listNoun, renBlob, renFin, Blob.toNoun, Termin.toNoun_bom, Tag.bom, unitNoun_link_none, formula60, formula61, slotLit] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (rw [row49_runs_nomm lib _ _ (by prove_fits)]) | (rw [row50_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, genNoun_fold, blob_fold]; done))) | (link_rw (turnT_link lib A A u) (first | rfl | assumption | (intro p hp gul tr; exact hf p gul tr))) | (link_rw (turnT_link lib Pole.toNoun Pole.toNoun (renPole u)) (first | rfl | assumption | (intro p hp gul tr; refine «s7/map-regs/$/$/^1».link lib p u hf hl2 ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ rfl gul tr <;> (first | assumption | prove_fits!)))) | (link_peek <;> (try link_norm [listNoun, renBlob, renFin, Blob.toNoun, Termin.toNoun_bom, Tag.bom, unitNoun_link_none, formula60, formula61, slotLit]) <;> try link_simp [«s7/map-regs/$/$».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, «row49/».nomm, «row50/».nomm, formula0_fold, formula14_fold, formula16_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula50_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula15_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula49_fold, formula28_fold, formula47_fold, formula48_fold, formula29_fold, formula42_fold, formula46_fold, formula30_fold, formula45_fold, formula31_fold, formula44_fold, formula32_fold, formula43_fold, formula33_fold, formula41_fold, formula34_fold, formula35_fold, formula30_canon, formula31_canon, formula32_canon, formula33_canon, formula2_fold_nested, formula22_fold_nested, listNoun, renBlob, renFin, Blob.toNoun, Termin.toNoun_bom, Tag.bom, unitNoun_link_none, formula60, formula61, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, renBlob, renFin, Blob.toNoun, Termin.toNoun_bom, Tag.bom, unitNoun_link_none, formula60, formula61, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, renBlob, renFin, Blob.toNoun, Termin.toNoun_bom, Tag.bom, unitNoun_link_none, formula60, formula61, slotLit]))
  all_goals (try grind)
  )

end Gen.ToStraight
end Link
end Formalization
