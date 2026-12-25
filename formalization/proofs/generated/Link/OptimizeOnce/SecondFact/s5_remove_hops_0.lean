import proofs.generated.Link.OptimizeOnce.SecondFact.Common
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_remove_hops_0_0

/-
Table `OptimizeOnce`, arm `s5/remove-hops/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/remove-hops/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev remove_hops_step_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/remove-hops/$/^0/$».row.k

theorem remove_hops_step_formula : store.env «s5/remove-hops/$/^0/$».row.f = formula8 := bell8_formula

theorem remove_hops_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-hops/$/^0/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s5/remove-hops/$/^0/$».nomm := remove_hops_step_formula ▸ «s5/remove-hops/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+remove-hops`** (generated), in the call form: on its subject with the variables
`o new saw blocks rev topo` any nouns that are their encodings, where the model `hopsStepG` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-hops/$/^0».link (lib : Lib) {ctx : Noun} (fuel : Nat) (blocks : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat)) (o : Nat) (new : TreapMap Hoon.mugF Blob) (saw : S) (topo : List Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : TreapMap Hoon.mugF Blob × S) (x_o x_new x_saw x_blocks x_rev x_topo : Noun),
      fits store remove_hops_step_context ctx → hopsStepG fuel blocks rev o new saw = some rs →
      x_o = (A o) → x_new = (HoonMap.toNoun Blob.toNoun new) → x_saw = (HoonSet.toNoun saw) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) → x_rev = (HoonMap.toNoun (listNoun A) rev) → x_topo = (listNoun A topo) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C (C x_o (C x_new x_saw)) (C formula9 (C (C x_blocks (C x_rev x_topo)) ctx)))) formula8
        = some (Tone.zero (C (HoonMap.toNoun Blob.toNoun rs.1) (HoonSet.toNoun rs.2))) := by
  link_no_info (
  intro rs x_o x_new x_saw x_blocks x_rev x_topo hctx he hx_o hx_new hx_saw hx_blocks hx_rev hx_topo gul tr; subst hx_o hx_new hx_saw hx_blocks hx_rev hx_topo; unfold hopsStepG at he
  all_goals (
    rcases hopsStepG_cases (fuel := fuel) (bl := blocks) (rev := rev) (o := o) (new := new) (saw := saw) he with ⟨h0, rfl⟩ | ⟨h0, b, hb, he2⟩ <;> clear he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [remove_hops_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-hops/$/^0/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, HoonSet.toNoun_empty, listNoun, formula48, hasIn_link, hasInT_link, formula33, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-hops/$/^0/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, HoonSet.toNoun_empty, listNoun, formula48, hasIn_link, hasInT_link, formula33, slotLit] | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/remove-hops/$/^0/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, HoonSet.toNoun_empty, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [HoonSet.toNoun_empty, listNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [HoonSet.toNoun_empty, listNoun, formula48, hasIn_link, hasInT_link, formula33, slotLit]) <;> try link_simp [«s5/remove-hops/$/^0/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, HoonSet.toNoun_empty, listNoun, formula48, hasIn_link, hasInT_link, formula33, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [HoonSet.toNoun_empty, listNoun, formula48, hasIn_link, hasInT_link, formula33, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonSet.toNoun_empty, listNoun, formula48, hasIn_link, hasInT_link, formula33, slotLit]))
  all_goals (try grind)
  )

end Gen.OptimizeOnce
end Link
end Formalization
