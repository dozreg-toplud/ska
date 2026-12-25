import proofs.generated.Link.SoftDone.SecondFact.Common
import proofs.generated.Link.SoftDone.SecondFact.s6_comp_soft_done_0

/-
Table `SoftDone`, arm `s6/comp/$/soft-done`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-done` knows of the context of its gate. -/
noncomputable abbrev soft_done_arm_context : Knowledge := Knowledge.slotP store [] «s6/comp/$/soft-done».row.k

theorem soft_done_arm_formula : store.env «s6/comp/$/soft-done».row.f = formula1 := bell1_formula

theorem soft_done_arm_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-done».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s6/comp/$/soft-done».nomm := soft_done_arm_formula ▸ «s6/comp/$/soft-done».runs_nomm lib gul t hx

/-- **The second fact of the gate `arm` of `+soft-done`** (generated), in the call form: on its subject with the variables ``
any nouns that are their encodings, the Nock of the pill is `softDoneL`. -/
theorem «s6/comp/$/soft-done».link (lib : Lib) {bat pay fr  : Noun} {cache sofs : Noun} {soft : TMk SoftCall} {sofp : TMk SoftPart} (hfr : fr = softFrame soft sofp cache sofs) (hl2 : slot? 262143 pay = some Pill.layer2) (hsr : ∀ k c, HoonMap.get (Map := TreapMap Hoon.mugF) soft k = some c → c.kin = 2 ∨ ∀ u : Noun, c.rin = some u → (ringOfNoun u).toNoun = u) (h_se : ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun) (o : Nat) (s : SoftCall) (r : Unit × Gen (TreapMap Hoon.mugF)), g'.drop = false → (s.kin = 2 ∨ ∀ u : Noun, s.rin = some u → (ringOfNoun u).toNoun = u) → softEmit o s g' = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C (A o) (softCallNoun s)) (C bat (C (genNoun g' fr') pay)))) formula2 = some (Tone.zero (genNoun r.2 fr'))) :
    ∀ (g : Gen (TreapMap Hoon.mugF)) (rs : (Unit) × Gen (TreapMap Hoon.mugF)),
      fits store soft_done_arm_context (C bat (C (genNoun g fr) pay)) → g.drop = false → softDoneL (Map := TreapMap Hoon.mugF) softEmit (TreapMap.tap soft) g = some rs →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr ((C bat (C (genNoun g fr) pay))) formula1
        = some (Tone.zero (genNoun rs.2 fr)) := by
  link_no_info (
  intro g rs  hctx hrun he  gul tr
  all_goals (
    subst hfr
    have h_lis := ringL_tap hsr)
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_done_arm_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-done».nomm, «row65/».nomm, formula0_fold, formula2_fold, formula1_fold, formula39_fold, formula65_fold, formula39_fold_nested, tapBy_link, formula40, softFrame, Tr.pairNoun, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-done».nomm, «row65/».nomm, formula0_fold, formula2_fold, formula1_fold, formula39_fold, formula65_fold, formula39_fold_nested, tapBy_link, formula40, softFrame, Tr.pairNoun, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, blob_fold, genNoun_fold] | (rw [row65_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/soft-done/^0».link lib _ (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) _ _ _ (by prove_fits_door) (by first | rfl | assumption) (by assumption) (by first | rfl | (simp [listNoun, softCallNoun_mk, softCallNoun_wut, softCallNoun_ne_atom, auxNoun_none, auxNoun_some, reqNoun_mk, unitNoun_link_none, unitNoun_link_some, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [tapBy_link, formula40, softFrame, Tr.pairNoun, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-done».nomm, «row65/».nomm, formula0_fold, formula2_fold, formula1_fold, formula39_fold, formula65_fold, formula39_fold_nested, tapBy_link, formula40, softFrame, Tr.pairNoun, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, blob_fold, genNoun_fold]) | link_context | (link_split_sym at he) | (link_stuck [tapBy_link, formula40, softFrame, Tr.pairNoun, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [tapBy_link, formula40, softFrame, Tr.pairNoun, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s6/comp/$/soft-done/^0/$ s6/comp/$/soft-done

end Gen.SoftDone
end Link
end Formalization
