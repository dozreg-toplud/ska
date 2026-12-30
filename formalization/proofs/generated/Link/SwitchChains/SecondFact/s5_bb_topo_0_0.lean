import proofs.generated.Link.SwitchChains.SecondFact.Common

/-
Table `SwitchChains`, arm `s5/bb-topo/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SwitchChains
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/bb-topo/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev bb_topo_step_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true] «s5/bb-topo/$/^0/$/^0/$».row.k

theorem bb_topo_step_formula : store.env «s5/bb-topo/$/^0/$/^0/$».row.f = formula0 := bell0_formula

theorem bb_topo_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s5/bb-topo/$/^0/$/^0/$».nomm := bb_topo_step_formula ▸ «s5/bb-topo/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+bb-topo`** (generated), in the call form: on its subject with the variables
`j out saw blocks` any nouns that are their encodings, where the model `dfsG` returns, the Nock of the pill returns its value. -/
theorem «s5/bb-topo/$/^0/$/^0».link (lib : Lib) {ctx so sout ssaw : Noun} {n : Nat} (j : Jmp) (out : List Nat) (saw : S) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) (hrec : ∀ (o : Nat) (out : List Nat) (saw : S) (rs : List Nat × S), dfsC blocks n o out saw = some rs → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (A o) (C (listNoun A out) (C (HoonSet.toNoun saw) (C formula2 (C (HoonMap.toNoun Blob.toNoun blocks) ctx)))))) formula1 = some (Tone.zero (C (listNoun A rs.1) (HoonSet.toNoun rs.2)))) :
    ∀ (rs : List Nat × S) (x_j x_out x_saw x_blocks : Noun),
      fits store bb_topo_step_context ctx → dfsG (fun o1 out1 saw1 => dfsC blocks n o1 out1 saw1) j.there out saw = some rs →
      x_j = j.toNoun → x_out = (listNoun A out) → x_saw = (HoonSet.toNoun saw) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C x_j (C x_out x_saw)) (C formula1 (C so (C sout (C ssaw (C formula2 (C x_blocks ctx)))))))) formula0
        = some (Tone.zero (C (listNoun A rs.1) (HoonSet.toNoun rs.2))) := by
  link_no_info (
  intro rs x_j x_out x_saw x_blocks hctx he hx_j hx_out hx_saw hx_blocks gul tr; subst hx_j hx_out hx_saw hx_blocks; unfold dfsG at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [bb_topo_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/bb-topo/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, Jmp.toNoun_mk, listNoun, HoonSet.toNoun_empty, formula33, hasIn_link, hasInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/bb-topo/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, Jmp.toNoun_mk, listNoun, HoonSet.toNoun_empty, formula33, hasIn_link, hasInT_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Jmp.toNoun_mk, listNoun, HoonSet.toNoun_empty, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Jmp.toNoun_mk, listNoun, HoonSet.toNoun_empty, formula33, hasIn_link, hasInT_link, slotLit]) <;> try link_simp [«s5/bb-topo/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, Jmp.toNoun_mk, listNoun, HoonSet.toNoun_empty, formula33, hasIn_link, hasInT_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [Jmp.toNoun_mk, listNoun, HoonSet.toNoun_empty, formula33, hasIn_link, hasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, listNoun, HoonSet.toNoun_empty, formula33, hasIn_link, hasInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
