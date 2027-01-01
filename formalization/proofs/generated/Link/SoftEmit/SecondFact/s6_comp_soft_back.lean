import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_emit
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_rets_regs
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_conv

/-
Table `SoftEmit`, arm `s6/comp/$/soft-back/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-back/$` knows of the context of its gate. -/
noncomputable abbrev soft_back_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/soft-back/$».row.k

theorem soft_back_formula : store.env «s6/comp/$/soft-back/$».row.f = formula34 := bell34_formula

theorem soft_back_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-back/$».row.k x) :
    minkR lib gul t x formula34 = nommG lib gul t x «s6/comp/$/soft-back/$».nomm := soft_back_formula ▸ «s6/comp/$/soft-back/$».runs_nomm lib gul t hx

/-- **The second fact of `+soft-back`** (generated): on the gate with the sample `[kon b rin rub]`, the Nock of the pill is `softBack`. -/
theorem «s6/comp/$/soft-back».link (lib : Lib) {bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF)) (hctx : fits store soft_back_context (C bat (C (genNoun g fr) pay))) (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) (hrun : g.drop = false) (mine : Rets) (hmine : slot? 31 fr = some mine.toNoun) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ r, softBack mine kon b rin rub g = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula34 (C (C (listNoun Pole.toNoun kon) (C b.toNoun (C (unitNoun Ring.toNoun rin) (A rub)))) (C bat (C (genNoun g fr) pay)))) formula34
      = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  intro r he gul tr; rcases mine with _ | ⟨p, q⟩; rw [softBack_one] at he; rotate_left; obtain ⟨v0, vs, ops, g1, g2, h1, h2, h3⟩ := softBack_pair he; clear he; rotate_left; all_goals (rcases rin with _ | u <;> dsimp only at *); intros
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [soft_back_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-back/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, doxBlob_fold, listNoun, Pole.toNoun, Termin.toNoun, unitNoun_link_none, unitNoun_link_some, List.append_assoc, Rets.toNoun, Tag.formC, Tag.jsp, Tag.jsf, Tag.csl, Tag.csf, Tag.dox, formula51, weld_link, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-back/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, doxBlob_fold, listNoun, Pole.toNoun, Termin.toNoun, unitNoun_link_none, unitNoun_link_some, List.append_assoc, Rets.toNoun, Tag.formC, Tag.jsp, Tag.jsf, Tag.csl, Tag.csf, Tag.dox, formula51, weld_link, blob_fold, genNoun_fold] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [«s6/comp/$/emit».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [genNoun_fold, blob_fold]; done))]) | (rw [«s6/comp/$/rets-regs».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [Rets.toNoun, Tag.formC, genNoun_fold, blob_fold]; done))]) | (rw [«s6/comp/$/conv».link_at_call lib (by prove_fits_door) (by first | rfl | assumption) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by link_call_hyp) (by first | rfl | (simp [Rets.toNoun, Tag.formC, listNoun, genNoun_fold, blob_fold]; done))]) | (rw [weldOne_link lib]) | (rw [weldCsl_link lib]) | (rw [weldCsf_link lib]) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, doxBlob_fold, listNoun, Pole.toNoun, Termin.toNoun, unitNoun_link_none, unitNoun_link_some, List.append_assoc, Rets.toNoun, Tag.formC, Tag.jsp, Tag.jsf, Tag.csl, Tag.csf, Tag.dox, formula51, weld_link, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/soft-back/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, doxBlob_fold, listNoun, Pole.toNoun, Termin.toNoun, unitNoun_link_none, unitNoun_link_some, List.append_assoc, Rets.toNoun, Tag.formC, Tag.jsp, Tag.jsf, Tag.csl, Tag.csf, Tag.dox, formula51, weld_link, blob_fold, genNoun_fold]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, doxBlob_fold, listNoun, Pole.toNoun, Termin.toNoun, unitNoun_link_none, unitNoun_link_some, List.append_assoc, Rets.toNoun, Tag.formC, Tag.jsp, Tag.jsf, Tag.csl, Tag.csf, Tag.dox, formula51, weld_link, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, doxBlob_fold, listNoun, Pole.toNoun, Termin.toNoun, unitNoun_link_none, unitNoun_link_some, List.append_assoc, Rets.toNoun, Tag.formC, Tag.jsp, Tag.jsf, Tag.csl, Tag.csf, Tag.dox, formula51, weld_link, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, doxBlob_fold, listNoun, Pole.toNoun, Termin.toNoun, unitNoun_link_none, unitNoun_link_some, List.append_assoc, Rets.toNoun, Tag.formC, Tag.jsp, Tag.jsf, Tag.csl, Tag.csf, Tag.dox, formula51, weld_link, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

theorem «s6/comp/$/soft-back».link_at_call (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} {kon : List Pole} {b : Bell} {rin : Option Ring} {rub : Nat} {r : (Nat) × Gen (TreapMap Hoon.mugF)} {x : Noun}
    (hctx : fits store soft_back_context (C bat (C (genNoun g fr) pay))) (hrun : g.drop = false) (mine : Rets) (hmine : slot? 31 fr = some mine.toNoun) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1)
    (he : softBack mine kon b rin rub g = some r) (hx : x = (C (listNoun Pole.toNoun kon) (C b.toNoun (C (unitNoun Ring.toNoun rin) (A rub))))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula34 (C x (C bat (C (genNoun g fr) pay)))) formula34 = some (Tone.zero (C (A r.1) (genNoun r.2 fr))) := by
  link_no_info (
  subst hx; exact «s6/comp/$/soft-back».link lib g hctx kon b rin rub hrun mine hmine hl2 hl1 r he gul tr
  )

end Gen.SoftEmit
end Link
end Formalization
