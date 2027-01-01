import proofs.generated.Link.CoerceSoft.SecondFact.Common
import proofs.generated.Link.CoerceSoft.SecondFact.s6_comp_mono_try_call

/-
Table `CoerceSoft`, arm `s6/comp/$/coerce-soft/$/^1/$@first-request`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceSoft
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/coerce-soft/$/^1/$@first-request` knows of the context of its gate. -/
noncomputable abbrev coerce_soft_tries_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true] «s6/comp/$/coerce-soft/$/^1/$».row.k

theorem coerce_soft_tries_formula : store.env «s6/comp/$/coerce-soft/$/^1/$».row.f = formula16 := bell16_formula

theorem coerce_soft_tries_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-soft/$/^1/$».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «s6/comp/$/coerce-soft/$/^1/$».nomm := coerce_soft_tries_formula ▸ «s6/comp/$/coerce-soft/$/^1/$».runs_nomm lib gul t hx

instance «s6/comp/$/coerce-soft/$/^1@first-request».keeps (nxt : Nat) (req : List (Nat × Need)) (fail : Nat) : KeepsDrop (coerceTry fail req nxt : CM (TreapMap Hoon.mugF) _) := by
  fun_induction coerceTry fail req nxt <;> keeps_drop

/-- **The second fact of the trap `tries` of `+coerce-soft`** (generated), in the call form: on its subject with the variables `nxt req fail tg l0 e0 a0 rq0 kn0`
any nouns that are their encodings, the Nock of the pill is `coerceTry`. -/
theorem «s6/comp/$/coerce-soft/$/^1@first-request».link (lib : Lib) {bat pay fr kr rin0 bd0 nr npn ndn thn : Noun} (nxt : Nat) (req : List (Nat × Need)) (fail : Nat) (hl2 : slot? 262143 pay = some Pill.layer2) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (Nat) × Gen (TreapMap Hoon.mugF)) (x_nxt x_req x_fail x_tg x_l0 x_e0 x_a0 x_rq0 x_kn0 : Noun),
      fits store coerce_soft_tries_context (C bat (C (genNoun g fr) pay)) → g.drop = false → coerceTry fail req nxt g = some rs →
      x_nxt = (A nxt) → x_req = (listNoun (fun x => (C (A x.1) (needNoun x.2))) req) → x_fail = (A fail) → x_tg = (A Tag.next) → x_l0 = (A 0) → x_e0 = (A 0) → x_a0 = (A 0) → x_rq0 = (A 0) → x_kn0 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C x_nxt (C x_req (C x_fail (C kr (C rin0 (C bd0 (C nr (C x_kn0 (C x_rq0 (C formula17 (C (C npn (C x_tg (C (C (C ndn x_l0) x_e0) (C x_a0 thn)))) (C bat (C (genNoun g fr) pay)))))))))))))) formula16
        = some (Tone.zero (C (A rs.1) (genNoun rs.2 fr))) := by
  link_no_info (
  fun_induction coerceTry fail req nxt <;> intro g rs x_nxt x_req x_fail x_tg x_l0 x_e0 x_a0 x_rq0 x_kn0 hctx hrun he hx_nxt hx_req hx_fail hx_tg hx_l0 hx_e0 hx_a0 hx_rq0 hx_kn0 gul tr <;> subst hx_nxt hx_req hx_fail hx_tg hx_l0 hx_e0 hx_a0 hx_rq0 hx_kn0
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [coerce_soft_tries_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/coerce-soft/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, monoTryCall_loop, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/coerce-soft/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, monoTryCall_loop, blob_fold, genNoun_fold] | (rw [«s6/comp/$/mono-try-call».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, monoTryCall_loop, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/coerce-soft/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula9_fold, formula8_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula4_fold_nested, formula12_fold_nested, listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, monoTryCall_loop, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, monoTryCall_loop, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, monoTryCall_loop, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

end Gen.CoerceSoft
end Link
end Formalization
