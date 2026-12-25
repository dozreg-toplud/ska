import proofs.generated.Link.OptimizeOnce.SecondFact.Common
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_remove_hops_0

/-
Table `OptimizeOnce`, arm `s5/remove-hops/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.OptimizeOnce
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-hops/$` knows of the context of its gate. -/
noncomputable abbrev remove_hops_context : Knowledge := Knowledge.slotP store [true, true] «s5/remove-hops/$».row.k

theorem remove_hops_formula : store.env «s5/remove-hops/$».row.f = formula9 := bell9_formula

theorem remove_hops_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-hops/$».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «s5/remove-hops/$».nomm := remove_hops_formula ▸ «s5/remove-hops/$».runs_nomm lib gul t hx

/-- **The second fact of `+remove-hops`** (generated): on the gate with the sample `[blocks rev topo]`, the Nock of the pill is `removeHopsT`. -/
theorem «s5/remove-hops».link (lib : Lib) {ctx : Noun} (hctx : fits store remove_hops_context ctx) (fuel : Nat) (blocks : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat)) (topo : List Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, removeHopsT S fuel blocks rev topo = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C (C (HoonMap.toNoun Blob.toNoun blocks) (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo))) ctx)) formula9 = some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))) := by
  link_no_info (
  intro r he gul tr; rw [removeHopsT_fold] at he; simp only [Option.map_eq_some_iff] at he; obtain ⟨⟨new, saw⟩, he, rfl⟩ := he; intros
  all_goals (try rw [remove_hops_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-hops/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, listNoun, flag, HoonMap.toNoun_empty, HoonSet.toNoun_empty, nil_eq_lsNoun, formula54, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-hops/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, listNoun, flag, HoonMap.toNoun_empty, HoonSet.toNoun_empty, nil_eq_lsNoun, formula54, slotLit] | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (roll_link lib (pn := A) (toN := fun s : TreapMap Hoon.mugF Blob × S => C (HoonMap.toNoun Blob.toNoun s.1) (HoonSet.toNoun s.2)) (gf := fun (o : Nat) (s : TreapMap Hoon.mugF Blob × S) => hopsStepG fuel blocks rev o s.1 s.2) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s' hi h gul tr; exact «s5/remove-hops/$/^0».link lib fuel blocks rev p s.1 s.2 topo hl2 s' _ _ _ _ _ _ (by first | prove_fits! | prove_fits_door!) h rfl rfl rfl rfl rfl rfl gul tr) | (simp [HoonMap.toNoun_empty, HoonSet.toNoun_empty]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, flag, HoonMap.toNoun_empty, HoonSet.toNoun_empty, nil_eq_lsNoun, formula54, slotLit]) <;> try link_simp [«s5/remove-hops/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, listNoun, flag, HoonMap.toNoun_empty, HoonSet.toNoun_empty, nil_eq_lsNoun, formula54, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, flag, HoonMap.toNoun_empty, HoonSet.toNoun_empty, nil_eq_lsNoun, formula54, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, flag, HoonMap.toNoun_empty, HoonSet.toNoun_empty, nil_eq_lsNoun, formula54, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, flag, HoonMap.toNoun_empty, HoonSet.toNoun_empty, nil_eq_lsNoun, formula54, slotLit]))
  all_goals (try grind)
  )

end Gen.OptimizeOnce
end Link
end Formalization
