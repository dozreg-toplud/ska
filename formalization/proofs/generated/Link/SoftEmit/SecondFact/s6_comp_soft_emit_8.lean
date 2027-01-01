import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_mono_try_call

/-
Table `SoftEmit`, arm `s6/comp/$/soft-emit/$/^8/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-emit/$/^8/$` knows of the context of its gate. -/
noncomputable abbrev soft_emit_last_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] «s6/comp/$/soft-emit/$/^8/$».row.k

theorem soft_emit_last_formula : store.env «s6/comp/$/soft-emit/$/^8/$».row.f = formula41 := bell41_formula

theorem soft_emit_last_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^8/$».row.k x) :
    minkR lib gul t x formula41 = nommG lib gul t x «s6/comp/$/soft-emit/$/^8/$».nomm := soft_emit_last_formula ▸ «s6/comp/$/soft-emit/$/^8/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `last` of `+soft-emit`** (generated), in the call form: on its subject with the variables `nxt tops fail`
any nouns that are their encodings, the Nock of the pill is `softTriesLoop`. -/
theorem «s6/comp/$/soft-emit/$/^8».link (lib : Lib) {bat pay fr df0 fl0 pes0 wkr0 kn0 tom0 flg lat0 hd0 tr0 op0 cu0 ax0 os0 : Noun} (nxt : Nat) (tops : List (Nat × Nat × Need)) (fail : Nat) (hl2 : slot? 262143 pay = some Pill.layer2) (hk_flg : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, false] «s6/comp/$/soft-emit/$/^8/$».row.k) flg) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (Nat) × Gen (TreapMap Hoon.mugF)) (x_nxt x_tops x_fail : Noun),
      fits store soft_emit_last_context (C bat (C (genNoun g fr) pay)) → g.drop = false → softTriesLoop (Map := TreapMap Hoon.mugF) fail tops nxt g = some rs →
      x_nxt = (A nxt) → x_tops = (listNoun (fun x => (C (A x.1) (C (A x.2.1) (needNoun x.2.2)))) tops) → x_fail = (A fail) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula41 (C x_nxt (C x_tops (C df0 (C x_fail (C fl0 (C pes0 (C wkr0 (C kn0 (C tom0 (C flg (C lat0 (C hd0 (C tr0 (C op0 (C cu0 (C ax0 (C formula42 (C os0 (C bat (C (genNoun g fr) pay))))))))))))))))))))) formula41
        = some (Tone.zero (C (A rs.1) (genNoun rs.2 fr))) := by
  link_no_info (
  fun_induction softTriesLoop (Map := TreapMap Hoon.mugF) fail tops nxt <;> intro g rs x_nxt x_tops x_fail hctx hrun he hx_nxt hx_tops hx_fail gul tr <;> subst hx_nxt hx_tops hx_fail
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_emit_last_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-emit/$/^8/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-emit/$/^8/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/mono-try-call».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | link_gen_open | (link_peek <;> (try link_norm [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-emit/$/^8/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
