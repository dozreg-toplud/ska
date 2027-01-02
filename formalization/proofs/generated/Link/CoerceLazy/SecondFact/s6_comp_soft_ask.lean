import proofs.generated.Link.CoerceLazy.SecondFact.Common
import proofs.generated.Link.CoerceLazy.SecondFact.s6_comp_soft_rel

/-
Table `CoerceLazy`, arm `s6/comp/$/soft-ask/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceLazy
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/soft-ask/$` knows of the context of its gate. -/
noncomputable abbrev soft_ask_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-ask/$».row.k

theorem soft_ask_formula : store.env «s6/comp/$/soft-ask/$».row.f = formula23 := bell23_formula

theorem soft_ask_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-ask/$».row.k x) :
    minkR lib gul t x formula23 = nommG lib gul t x «s6/comp/$/soft-ask/$».nomm := soft_ask_formula ▸ «s6/comp/$/soft-ask/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-ask`** (generated): on the gate with the sample `[l src ned x]`, the Nock of the pill is `softAsk`. -/
theorem «s6/comp/$/soft-ask».link (lib : Lib) {bat pay cache sofs : Noun} (g : GenSf (TreapMap Hoon.mugF)) (hctx : fits store soft_ask_context (C bat (C (genSfNoun g cache sofs) pay))) (l : Nat) (src : Nat) (ned : Need) (x : Nat) (hrun : g.g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ r, softAsk l src ned x g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula23 (C (C (A l) (C (A src) (C (needNoun ned) (A x)))) (C bat (C (genSfNoun g cache sofs) pay)))) formula23
      = some (Tone.zero (genSfNoun r.2 cache sofs)) := by
  link_no_info (
  unfold softAsk; intros
  all_goals (obtain ⟨⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩, g_soft, g_sofp⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftS, genSfNoun, softFrame] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try link_drops_soft)
  all_goals (try rw [soft_ask_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-ask/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula44, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-ask/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula44, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row56_runs_nomm lib _ _ (by prove_fits)]) | (rw [row57_runs_nomm lib _ _ (by prove_fits)]) | (rw [row58_runs_nomm lib _ _ (by prove_fits)]) | (rw [row59_runs_nomm lib _ _ (by prove_fits)]) | (rw [row60_runs_nomm lib _ _ (by prove_fits)]) | (rw [row61_runs_nomm lib _ _ (by prove_fits)]) | (rw [row62_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row90_runs_nomm lib _ _ (by prove_fits)]) | (rw [row99_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/comp/$/soft-rel».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done) | (first | omega | (exact gep_pos (by assumption))))) | (rw [wut_hoonMap softCallNoun _ _ _ (by assumption)]) | (rw [slot4_tr softCallNoun _ _ _ (by assumption)]) | (rw [slot5_tr softCallNoun _ _ _ (by assumption)]) | (erw [jabSoftReq_link lib]; (case h => assumption); (case hg => (intro i gul tr; cases i; link_simp [slotLit, softCallNoun_mk, reqNoun_mk, listNoun]; done))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula44, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftS, genSfNoun, softFrame]) <;> try link_simp [«s6/comp/$/soft-ask/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula44, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula44, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftS, genSfNoun, softFrame] <;> (try link_drops) <;> (try link_drops_soft))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula44, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame]))
  all_goals (try grind)
  )

theorem «s6/comp/$/soft-ask».link_at_call (lib : Lib) {bat pay cache sofs : Noun} {gg : Gen (Compiler.TreapMap Hoon.mugF)} {soft : TMk SoftCall} {sofp : TMk SoftPart} {l : Nat} {src : Nat} {ned : Need} {x : Nat} {r : (Unit) × GenSf (Compiler.TreapMap Hoon.mugF)} {xN : Noun}
    (hctx : fits store soft_ask_context (C bat (C (genNoun gg (C cache (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))) (hrun : gg.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1)
    (he : softAsk l src ned x ⟨gg, soft, sofp⟩ = some r) (hx : xN = (C (A l) (C (A src) (C (needNoun ned) (A x))))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula23 (C xN (C bat (C (genNoun gg (C cache (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)))) formula23 = some (Tone.zero (genNoun r.2.g (C cache (C (HoonMap.toNoun softCallNoun r.2.soft) (C (HoonMap.toNoun softPartNoun r.2.sofp) sofs))))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/soft-ask».link lib (cache := cache) (sofs := sofs) ⟨gg, soft, sofp⟩ hctx l src ned x hrun hl2 hl1 r he gul tr
  )

end Gen.CoerceLazy
end Link
end Formalization
