import proofs.generated.Link.Alias.SecondFact.Common
import proofs.generated.Link.Alias.SecondFact.s5_alias_0

/-
Table `Alias`, arm `s5/alias/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Alias
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/alias/$` knows of the context of its gate. -/
noncomputable abbrev alias_context : Knowledge := Knowledge.slotP store [true, true] «s5/alias/$».row.k

theorem alias_formula : store.env «s5/alias/$».row.f = formula21 := bell21_formula

theorem alias_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$».row.k x) :
    minkR lib gul t x formula21 = nommG lib gul t x «s5/alias/$».nomm := alias_formula ▸ «s5/alias/$».runs_nomm lib gul t hx

/-- **The second fact of `+alias`** (generated): on the gate with the sample `[n_args blocks rev topo]`, the Nock of the pill is `aliasL`. -/
theorem «s5/alias».link (lib : Lib) {ctx : Noun} (hctx : fits store alias_context ctx) (n_args : Nat) (blocks : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat)) (topo : List Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, aliasL n_args blocks rev topo = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C (C (A n_args) (C (HoonMap.toNoun Blob.toNoun blocks) (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo)))) ctx)) formula21 = some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))) := by
  link_no_info (
  unfold aliasL; intro r he gul tr; intros
  all_goals (try rw [alias_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, agenN_init, flagK_eq, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, agenN_init, flagK_eq, slotLit] | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/alias/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, agenN, flagK_true, flagK_false, nock_exec, *]; done))) | (erw [bakeGate_link lib (ab := A 0) (fun gul tr => listMold_bunt lib gul tr)]) | (erw [revRun_link lib rev]) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, agenN_init, flagK_eq, slotLit]) <;> try link_simp [«s5/alias/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, agenN_init, flagK_eq, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, agenN_init, flagK_eq, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, agenN_init, flagK_eq, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, agenN_init, flagK_eq, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
