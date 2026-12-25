import proofs.generated.Link.SoftDone.SecondFact.Common

/-
Table `SoftDone`, arm `s6/comp/$/soft-done/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftDone
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/soft-done/^0/$` knows of the context of its gate. -/
noncomputable abbrev soft_done_loop_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-done/^0/$».row.k

theorem soft_done_loop_formula : store.env «s6/comp/$/soft-done/^0/$».row.f = formula0 := bell0_formula

theorem soft_done_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-done/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/comp/$/soft-done/^0/$».nomm := soft_done_loop_formula ▸ «s6/comp/$/soft-done/^0/$».runs_nomm lib gul t hx

instance «s6/comp/$/soft-done/^0».keeps (lis : List (Nat × SoftCall)) : KeepsDrop (softDoneL (Map := TreapMap Hoon.mugF) softEmit lis : CM (TreapMap Hoon.mugF) _) := by
  fun_induction softDoneL (Map := TreapMap Hoon.mugF) softEmit lis <;> keeps_drop

/-- **The second fact of the trap `loop` of `+soft-done`** (generated), in the call form: on its subject with the variables `lis`
any nouns that are their encodings, the Nock of the pill is `softDoneL`. -/
theorem «s6/comp/$/soft-done/^0».link (lib : Lib) {bat pay fr  : Noun} (lis : List (Nat × SoftCall)) (h_lis : ∀ p ∈ lis, p.2.kin = 2 ∨ ∀ u : Noun, p.2.rin = some u → (ringOfNoun u).toNoun = u) (h_se : ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun) (o : Nat) (s : SoftCall) (r : Unit × Gen (TreapMap Hoon.mugF)), g'.drop = false → (s.kin = 2 ∨ ∀ u : Noun, s.rin = some u → (ringOfNoun u).toNoun = u) → softEmit o s g' = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C (A o) (softCallNoun s)) (C bat (C (genNoun g' fr') pay)))) formula2 = some (Tone.zero (genNoun r.2 fr'))) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (Unit) × Gen (TreapMap Hoon.mugF)) (x_lis : Noun),
      fits store soft_done_loop_context (C bat (C (genNoun g fr) pay)) → g.drop = false → softDoneL (Map := TreapMap Hoon.mugF) softEmit lis g = some rs →
      x_lis = (listNoun (fun x => (C (A x.1) (softCallNoun x.2))) lis) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C x_lis (C bat (C (genNoun g fr) pay)))) formula0
        = some (Tone.zero (genNoun rs.2 fr)) := by
  link_no_info (
  fun_induction softDoneL (Map := TreapMap Hoon.mugF) softEmit lis <;> intro g rs x_lis hctx hrun he hx_lis gul tr <;> subst hx_lis
  all_goals (
    try (have h_r1 := ringL_head h_lis; have h_lt := ringL_tail h_lis))
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_done_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-done/^0/$».nomm, «row64/».nomm, formula0_fold, formula2_fold, formula1_fold, formula37_fold, formula64_fold, formula37_fold_nested, listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-done/^0/$».nomm, «row64/».nomm, formula0_fold, formula2_fold, formula1_fold, formula37_fold, formula64_fold, formula37_fold_nested, listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, blob_fold, genNoun_fold] | (rw [row64_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (rw [h_se _ _ _ _ _ (by first | rfl | assumption) (by assumption) (by assumption)]) | (link_peek <;> (try link_norm [listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-done/^0/$».nomm, «row64/».nomm, formula0_fold, formula2_fold, formula1_fold, formula37_fold, formula64_fold, formula37_fold_nested, listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, blob_fold, genNoun_fold]) | link_context | link_split_if | (link_stuck [listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

end Gen.SoftDone
end Link
end Formalization
