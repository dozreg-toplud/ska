import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_rev_cfg_0

/-
Table `SwitchChains`, arm `s5/rev-cfg/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/rev-cfg/$` knows of the context of its gate. -/
noncomputable abbrev rev_cfg_context : Knowledge := Knowledge.slotP store [true, true] «s5/rev-cfg/$».row.k

theorem rev_cfg_formula : store.env «s5/rev-cfg/$».row.f = formula5 := bell5_formula

theorem rev_cfg_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s5/rev-cfg/$».nomm := rev_cfg_formula ▸ «s5/rev-cfg/$».runs_nomm lib gul t hx

/-- **The second fact of `+rev-cfg`** (generated): on the gate with the sample `[blocks topo_set]`, the Nock of the pill is `revCfgC`. -/
theorem «s5/rev-cfg».link (lib : Lib) {ctx : Noun} (hctx : fits store rev_cfg_context ctx) (blocks : TreapMap Hoon.mugF Blob) (topo_set : S) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (HoonMap.toNoun Blob.toNoun blocks) (HoonSet.toNoun topo_set)) ctx)) formula5
      = some (Tone.zero (HoonMap.toNoun (listNoun A) (revCfgC blocks topo_set))) := by
  link_no_info (
  intro gul tr; have hr := revCfgC_fold blocks topo_set; generalize revCfgC blocks topo_set = r at hr ⊢; intros
  all_goals (try link_norm [HoonSet.toNoun_empty, HoonMap.toNoun_empty, formula39, slotLit])
  all_goals (try rw [rev_cfg_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/rev-cfg/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, HoonSet.toNoun_empty, HoonMap.toNoun_empty, formula39, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/rev-cfg/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, HoonSet.toNoun_empty, HoonMap.toNoun_empty, formula39, slotLit] | (link_rw (repByK_link lib Blob.toNoun (fun s : TreapMap Hoon.mugF (List Nat) => HoonMap.toNoun (listNoun A) s) (fun k s => (HoonMap.get blocks k).bind fun v => revStepO topo_set k v s) (fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro k v hk s s2 hi h gul tr; simp only [hk, Option.bind_some] at h; exact «s5/rev-cfg/$/^0».link lib k v s topo_set hl2 s2 _ _ _ _ (by first | prove_fits! | prove_fits_door!) h rfl rfl rfl rfl gul tr) | (simp [HoonMap.toNoun_empty]; done))) | (link_peek <;> (try link_norm [HoonSet.toNoun_empty, HoonMap.toNoun_empty, formula39, slotLit]) <;> try link_simp [«s5/rev-cfg/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula30_fold, formula2_fold_nested, formula20_fold_nested, HoonSet.toNoun_empty, HoonMap.toNoun_empty, formula39, slotLit]) | link_context | link_split_if | (link_stuck [HoonSet.toNoun_empty, HoonMap.toNoun_empty, formula39, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonSet.toNoun_empty, HoonMap.toNoun_empty, formula39, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
