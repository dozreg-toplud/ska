import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_gep

/-
Table `SoftEmit`, arm `s6/comp/$/soft-fits/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/soft-fits/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev soft_fits_ok_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s6/comp/$/soft-fits/$/^0/$/^0/$».row.k

theorem soft_fits_ok_formula : store.env «s6/comp/$/soft-fits/$/^0/$/^0/$».row.f = formula20 := bell20_formula

theorem soft_fits_ok_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-fits/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula20 = nommG lib gul t x «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm := soft_fits_ok_formula ▸ «s6/comp/$/soft-fits/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `ok` of `+soft-fits`** (generated), in the call form: on its subject with the variables
`k x node pre axs` any nouns that are their encodings, where the model `softOk` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/soft-fits/$/^0/$/^0».link (lib : Lib) {ctx ned : Noun} (k : Nat) (x : Nat) (node : Nat) (pre : Nat) (axs : List (Nat × Nat)) (hl1 : slot? 2097151 ctx = some Pill.layer1) (hl2 : slot? 1048575 ctx = some Pill.layer2) :
    ∀ (rs : Bool) (x_k x_x x_node x_pre x_axs : Noun),
      fits store soft_fits_ok_context ctx → softOk axs node pre x k = some rs →
      x_k = (A k) → x_x = (A x) → x_node = (A node) → x_pre = (A pre) → x_axs = (HoonMap.toNoun A (alMap axs)) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula20 (C x_k (C formula21 (C x_x (C formula22 (C (C ned (C x_node (C x_pre x_axs))) ctx)))))) formula20
        = some (Tone.zero (flag rs)) := by
  link_no_info (
  intro rs x_k x_x x_node x_pre x_axs hctx he hx_k hx_x hx_node hx_pre hx_axs gul tr; subst hx_k hx_x hx_node hx_pre hx_axs; unfold softOk at he
  all_goals (
    obtain ⟨y31, hy31, hyd31⟩ := slot_some_of_fits (mkStore_ok _) (ax := 31) (by rfl) (by rfl) hctx
    have h_gep : ∀ r, gep pre x = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C (A pre) (A x)) y31)) formula3 = some (Tone.zero (unitNoun A r)) := fun r hr gul tr => «s6/gep».link lib (ctx := y31) (le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) hyd31) pre x (by link_part) (by link_part) r hr gul tr
    (try (rcases hgep : gep pre x with _ | _ | ga <;> simp only [hgep, Option.map_some, Option.map_none] at he <;> (try (have h_g := h_gep _ hgep)))))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [soft_fits_ok_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-fits/$/^0/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, alMap_cons, alMap_nil, get_alMap, unitNoun_link_none, unitNoun_link_some, formula46, formula49, getBy_link, getByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-fits/$/^0/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, alMap_cons, alMap_nil, get_alMap, unitNoun_link_none, unitNoun_link_some, formula46, formula49, getBy_link, getByT_link, slotLit] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (peg_link lib) (first | omega | assumption | (simp [nock_exec, *]; done) | (first | omega | (exact gep_pos (by assumption))))) | (link_rw («s6/gep».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done) | (first | omega | assumption | (apply metF_mono; omega) | (exact Nat.two_pow_pos _) | (simp [nock_exec, *]; done)) | (first | omega | (exact gep_pos (by assumption))))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [alMap_cons, alMap_nil, genNoun_fold, blob_fold]; done) | (first | omega | (exact gep_pos (by assumption))))) | (link_peek <;> (try link_norm [alMap_cons, alMap_nil, get_alMap, unitNoun_link_none, unitNoun_link_some, formula46, formula49, getBy_link, getByT_link, slotLit]) <;> try link_simp [«s6/comp/$/soft-fits/$/^0/$/^0/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, alMap_cons, alMap_nil, get_alMap, unitNoun_link_none, unitNoun_link_some, formula46, formula49, getBy_link, getByT_link, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [alMap_cons, alMap_nil, get_alMap, unitNoun_link_none, unitNoun_link_some, formula46, formula49, getBy_link, getByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [alMap_cons, alMap_nil, get_alMap, unitNoun_link_none, unitNoun_link_some, formula46, formula49, getBy_link, getByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
