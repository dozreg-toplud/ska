import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_bb_topo_0

/-
Table `SwitchChains`, arm `s5/bb-topo/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/bb-topo/$` knows of the context of its gate. -/
noncomputable abbrev bb_topo_context : Knowledge := Knowledge.slotP store [true, true] «s5/bb-topo/$».row.k

theorem bb_topo_formula : store.env «s5/bb-topo/$».row.f = formula2 := bell2_formula

theorem bb_topo_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s5/bb-topo/$».nomm := bb_topo_formula ▸ «s5/bb-topo/$».runs_nomm lib gul t hx

/-- **The second fact of `+bb-topo`** (generated): on the gate with the sample `[blocks]`, the Nock of the pill is `bbTopoC`. -/
theorem «s5/bb-topo».link (lib : Lib) {ctx : Noun} (hctx : fits store bb_topo_context ctx) (fuel : Nat) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, bbTopoC S fuel blocks = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (HoonMap.toNoun Blob.toNoun blocks) ctx)) formula2 = some (Tone.zero (listNoun A r)) := by
  link_no_info (
  unfold bbTopoC; intro r he gul tr; simp only [Option.map_eq_some_iff] at he; obtain ⟨⟨r1, sw⟩, he, rfl⟩ := he; intros
  all_goals (try rw [bb_topo_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/bb-topo/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/bb-topo/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, slotLit] | (link_rw («s5/bb-topo/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, HoonSet.toNoun_empty, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, slotLit]) <;> try link_simp [«s5/bb-topo/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, listNoun, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, listNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
