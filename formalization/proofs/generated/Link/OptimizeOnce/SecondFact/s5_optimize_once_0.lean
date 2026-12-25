import proofs.generated.Link.OptimizeOnce.SecondFact.Common
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_bb_topo
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_rev_cfg
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_remove_hops
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_remove_useless_branching

/-
Table `OptimizeOnce`, arm `s5/optimize-once/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/optimize-once/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev optimize_once_struct_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s5/optimize-once/$/^0/$».row.k

theorem optimize_once_struct_formula : store.env «s5/optimize-once/$/^0/$».row.f = formula12 := bell12_formula

theorem optimize_once_struct_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize-once/$/^0/$».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «s5/optimize-once/$/^0/$».nomm := optimize_once_struct_formula ▸ «s5/optimize-once/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `struct` of `+optimize-once`** (generated), in the call form: on its subject with the variables
`bl tt rev h0` any nouns that are their encodings, where the model `structG` returns, the Nock of the pill returns its value. -/
theorem «s5/optimize-once/$/^0».link (lib : Lib) {ctx nd na : Noun} (mid : BlM → Option (Bool × BlM)) (fuel : Nat) (n : Nat) (bl : BlM) (tt : List Nat) (rev : RevM) (hl2 : slot? 131071 ctx = some Pill.layer2) (h_mid : ∀ (b : BlM) (r : Bool × BlM), mid b = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (HoonMap.toNoun Blob.toNoun b) ctx)) formula16 = some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2)))) :
    ∀ (rs : (List Nat × TreapMap Hoon.mugF (List Nat)) × TreapMap Hoon.mugF Blob) (x_bl x_tt x_rev x_h0 : Noun),
      fits store optimize_once_struct_context ctx → structG mid fuel n bl tt rev = some rs →
      x_bl = (HoonMap.toNoun Blob.toNoun bl) → x_tt = (listNoun A tt) → x_rev = (HoonMap.toNoun (listNoun A) rev) → x_h0 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C x_rev (C (C x_h0 x_tt) (C formula13 (C (C nd (C na x_bl)) ctx))))) formula12
        = some (Tone.zero (C (C (listNoun A rs.1.1) (HoonMap.toNoun (listNoun A) rs.1.2)) (HoonMap.toNoun Blob.toNoun rs.2))) := by
  link_no_info (
  fun_induction structG mid fuel n bl tt rev <;> intro rs x_bl x_tt x_rev x_h0 hctx he hx_bl hx_tt hx_rev hx_h0 gul tr <;> subst hx_bl hx_tt hx_rev hx_h0
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    have h_hops := fun (c : Noun) (hc : fits store remove_hops_context c) (h2 : slot? 131071 c = some Pill.layer2) (b : BlM) (rv : RevM) (t : List Nat) (r : Bool × BlM) (h : removeHopsT S fuel b rv (0 :: t) = some r) (gul : Noun) (tr : Trace) => «s5/remove-hops».link lib hc fuel b rv (0 :: t) h2 r h gul tr
    simp only [topo_open] at h_hops
    have h_sya := fun (gul : Noun) (tr : Trace) => (show minkR lib gul tr Pill.layer2 formula15 = some (Tone.zero (C formula14 (C syBunt (C nlBat Pill.layer2)))) from syArm_link lib gul tr)
    have h_syg := fun (l : List Nat) (B gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula14 (C (listNoun A l) (C B Pill.layer2))) formula14 = some (Tone.zero (HoonSet.toNoun (syL l))) from syGate_link lib l B gul tr)
    have h_syc := fun (o : Nat) (l : List Nat) (B gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula14 (C (C (A o) (listNoun A l)) (C B Pill.layer2))) formula14 = some (Tone.zero (HoonSet.toNoun (syL (o :: l)))) from syGate_link lib (o :: l) B gul tr)
    (try (
      have h_rev_cfg : ∀ (blocks : TreapMap Hoon.mugF Blob) (topo_set : S) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (HoonMap.toNoun Blob.toNoun blocks) (HoonSet.toNoun topo_set)) ctx)) formula5
              = some (Tone.zero (HoonMap.toNoun (listNoun A) (revCfgC blocks topo_set))) :=
          fun blocks topo_set gul tr => «s5/rev-cfg».link lib (ctx := ctx) (by prove_fits!) blocks topo_set (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [HoonMap.toNoun_empty] at h_rev_cfg)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [optimize_once_struct_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/optimize-once/$/^0/$».nomm, «row32/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula18_fold, formula20_fold, formula21_fold, formula32_fold, formula2_fold_nested, listNoun, flag, topo_open, sy_cons_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/optimize-once/$/^0/$».nomm, «row32/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula18_fold, formula20_fold, formula21_fold, formula32_fold, formula2_fold_nested, listNoun, flag, topo_open, sy_cons_link, slotLit] | (rw [row32_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/bb-topo».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s5/rev-cfg».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [HoonSet.toNoun_empty, nock_exec, *]; done))) | (link_rw («s5/remove-hops».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [listNoun, nock_exec, *]; done))) | (link_rw («s5/remove-useless-branching».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, genNoun_fold, blob_fold]; done))) | (rw [h_sya]) | (rw [h_syg]) | (rw [h_syc]) | (link_rw (h_hops) (first | assumption | prove_fits! | prove_fits_door!)) | (link_rw (h_mid) (first | assumption)) | (link_peek <;> (try link_norm [listNoun, flag, topo_open, sy_cons_link, slotLit]) <;> try link_simp [«s5/optimize-once/$/^0/$».nomm, «row32/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula18_fold, formula20_fold, formula21_fold, formula32_fold, formula2_fold_nested, listNoun, flag, topo_open, sy_cons_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, flag, topo_open, sy_cons_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, flag, topo_open, sy_cons_link, slotLit]))
  all_goals (try grind)
  )

end Gen.OptimizeOnce
end Link
end Formalization
