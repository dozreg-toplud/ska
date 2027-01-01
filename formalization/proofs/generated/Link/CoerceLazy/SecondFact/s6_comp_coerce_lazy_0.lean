import proofs.generated.Link.CoerceLazy.SecondFact.Common
import proofs.generated.Link.CoerceLazy.SecondFact.s6_comp_add_ops
import proofs.generated.Link.CoerceLazy.SecondFact.s6_comp_coerce_sure

/-
Table `CoerceLazy`, arm `s6/comp/$/coerce-lazy/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/coerce-lazy/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev coerce_lazy_ent_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/comp/$/coerce-lazy/$/^0/$».row.k

theorem coerce_lazy_ent_formula : store.env «s6/comp/$/coerce-lazy/$/^0/$».row.f = formula39 := bell39_formula

theorem coerce_lazy_ent_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-lazy/$/^0/$».row.k x) :
    minkR lib gul t x formula39 = nommG lib gul t x «s6/comp/$/coerce-lazy/$/^0/$».nomm := coerce_lazy_ent_formula ▸ «s6/comp/$/coerce-lazy/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the gate `ent` of `+coerce-lazy`** (generated), in the call form: on its subject with the variables `e ned less`
any nouns that are their encodings, the Nock of the pill is `coerceEntS`. -/
theorem «s6/comp/$/coerce-lazy/$/^0».link (lib : Lib) {bat pay cache sofs kon0 ned0 o0 laz0 : Noun} {g0 : GenSf (TreapMap Hoon.mugF)} (e : LazyEnt S) (ned : Need) (less : Cape) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (rs : (Unit) × GenSf (TreapMap Hoon.mugF)) (x_e x_ned x_less : Noun),
      fits store coerce_lazy_ent_context (C bat (C (genSfNoun g0 cache sofs) pay)) → gg.drop = false → coerceEntS ned less e.o e.sure ⟨gg, soft, sofp⟩ = some rs →
      x_e = (lazyEntNoun e) → x_ned = (needNoun ned) → x_less = less.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula39 (C (C x_e (genNoun gg (C cache (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs))))) (C (C x_ned kon0) (C formula40 (C (C ned0 (C o0 (C laz0 x_less))) (C bat (C (genSfNoun g0 cache sofs) pay))))))) formula39
        = some (Tone.zero (genNoun rs.2.g (C cache (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs))))) := by
  link_no_info (
  intro gg soft sofp rs x_e x_ned x_less hctx hrun he hx_e hx_ned hx_less gul tr; subst hx_e hx_ned hx_less; unfold coerceEntS at he
  all_goals (
    obtain ⟨⟨⟨n1, kon⟩, ⟨g1, soft1, sofp1⟩⟩, h1, h20⟩ := Option.bind_eq_some_iff.mp he
    clear he
    obtain ⟨⟨⟩, ⟨gr, softr, sofpr⟩⟩ := rs
    have h2 : konAdd e.o kon ⟨g1, soft1, sofp1⟩ = some ((), ⟨gr, softr, sofpr⟩) := h20
    clear h20
    have hd1 : g1.drop = false := (coerceLazyS_drop (fun u => inferInstance) h1).trans hrun
    rcases kon with _ | ⟨k0, ks⟩
    cases h2
    rotate_left
    obtain ⟨g2, h3, h4⟩ := liftS_step.mp (show liftS (addOps e.o (k0 :: ks)) ⟨g1, soft1, sofp1⟩ = some ((), ⟨gr, softr, sofpr⟩) from h2); cases h4; clear h2
    rotate_left)
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := gg; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftS, genSfNoun, softFrame] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try link_drops_soft)
  all_goals (try rw [coerce_lazy_ent_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/coerce-lazy/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/coerce-lazy/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row56_runs_nomm lib _ _ (by prove_fits)]) | (rw [row57_runs_nomm lib _ _ (by prove_fits)]) | (rw [row58_runs_nomm lib _ _ (by prove_fits)]) | (rw [row59_runs_nomm lib _ _ (by prove_fits)]) | (rw [row60_runs_nomm lib _ _ (by prove_fits)]) | (rw [row61_runs_nomm lib _ _ (by prove_fits)]) | (rw [row62_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row90_runs_nomm lib _ _ (by prove_fits)]) | (rw [row99_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/add-ops».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [genNoun_fold, blob_fold]; done))]) | (rw [«s6/comp/$/coerce-sure».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, genNoun_fold, blob_fold]; done))]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftS, genSfNoun, softFrame]) <;> try link_simp [«s6/comp/$/coerce-lazy/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftS, genSfNoun, softFrame])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true, liftS, genSfNoun, softFrame] <;> (try link_drops) <;> (try link_drops_soft))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, listNoun, blob_fold, genNoun_fold, liftS, genSfNoun, softFrame]))
  all_goals (try grind)
  )

end Gen.CoerceLazy
end Link
end Formalization
