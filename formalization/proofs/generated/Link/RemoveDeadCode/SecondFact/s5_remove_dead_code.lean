import proofs.generated.Link.RemoveDeadCode.SecondFact.Common
import proofs.generated.Link.RemoveDeadCode.SecondFact.s5_remove_dead_code_0

/-
Table `RemoveDeadCode`, arm `s5/remove-dead-code/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveDeadCode
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-dead-code/$` knows of the context of its gate. -/
noncomputable abbrev remove_dead_code_context : Knowledge := Knowledge.slotP store [true, true] «s5/remove-dead-code/$».row.k

theorem remove_dead_code_formula : store.env «s5/remove-dead-code/$».row.f = formula4 := bell4_formula

theorem remove_dead_code_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-dead-code/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s5/remove-dead-code/$».nomm := remove_dead_code_formula ▸ «s5/remove-dead-code/$».runs_nomm lib gul t hx

/-- **The second fact of `+remove-dead-code`** (generated): on the gate with the sample `[blocks rev_topo]`, the Nock of the pill is `removeDeadCodeC`. -/
theorem «s5/remove-dead-code».link (lib : Lib) {ctx : Noun} (hctx : fits store remove_dead_code_context ctx) (blocks : TreapMap Hoon.mugF Blob) (rev_topo : List Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, removeDeadCodeC blocks rev_topo = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (C (HoonMap.toNoun Blob.toNoun blocks) (listNoun A rev_topo)) ctx)) formula4 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  link_no_info (
  unfold removeDeadCodeC; intro r he gul tr
  all_goals (try rw [remove_dead_code_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-dead-code/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, listNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-dead-code/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, listNoun, slotLit] | (link_rw («s5/remove-dead-code/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, nock_exec, *]; done))) | (link_rw («s5/remove-dead-code/$/^0».link lib) (first | assumption | prove_fits | exact nil_eq_setN | exact nil_eq_blocks | rfl)) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, slotLit]) <;> try link_simp [«s5/remove-dead-code/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, listNoun, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveDeadCode
end Link
end Formalization
