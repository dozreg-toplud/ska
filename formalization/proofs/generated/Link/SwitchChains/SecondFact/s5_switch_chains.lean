import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_bb_topo
import proofs.generated.Link.SwitchChains.SecondFact.s5_rev_cfg
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_1
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_8
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_9

/-
Table `SwitchChains`, arm `s5/switch-chains/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/switch-chains/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_context : Knowledge := Knowledge.slotP store [true, true] «s5/switch-chains/$».row.k

theorem switch_chains_formula : store.env «s5/switch-chains/$».row.f = formula26 := bell26_formula

theorem switch_chains_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$».row.k x) :
    minkR lib gul t x formula26 = nommG lib gul t x «s5/switch-chains/$».nomm := switch_chains_formula ▸ «s5/switch-chains/$».runs_nomm lib gul t hx

/-- **The second fact of `+switch-chains`** (generated): on the gate with the sample `[blocks]`, the Nock of the pill is `switchChainsC`. -/
theorem «s5/switch-chains».link (lib : Lib) {ctx : Noun} (hctx : fits store switch_chains_context ctx) (fuel : Nat) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) (hl1 : slot? 262143 ctx = some Pill.layer1) :
    ∀ r, switchChainsC fuel blocks = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula26 (C (HoonMap.toNoun Blob.toNoun blocks) ctx)) formula26 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  link_no_info (
  have h_sya := fun (gul : Noun) (tr : Trace) => (show minkR lib gul tr Pill.layer2 formula31 = some (Tone.zero (C formula29 (C syBunt (C nlBat Pill.layer2)))) from syArm_link lib gul tr)
  have h_syg := fun (l : List Nat) (B gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula29 (C (listNoun A l) (C B Pill.layer2))) formula29 = some (Tone.zero (HoonSet.toNoun (syL l))) from syGate_link lib l B gul tr)
  have h_syc := fun (o : Nat) (l : List Nat) (B gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula29 (C (C (A o) (listNoun A l)) (C B Pill.layer2))) formula29 = some (Tone.zero (HoonSet.toNoun (syL (o :: l)))) from syGate_link lib (o :: l) B gul tr)
  have h_fcas : (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) formula19) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula20 := rfl
  (try (
    have h_rev_cfg : ∀ (blocks : TreapMap Hoon.mugF Blob) (topo_set : S) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (HoonMap.toNoun Blob.toNoun blocks) (HoonSet.toNoun topo_set)) ctx)) formula5
            = some (Tone.zero (HoonMap.toNoun (listNoun A) (revCfgC blocks topo_set))) :=
        fun blocks topo_set gul tr => «s5/rev-cfg».link lib (ctx := ctx) (by prove_fits!) blocks topo_set (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [HoonMap.toNoun_empty] at h_rev_cfg)
    skip))
  intro r he gul tr; simp only [switchChainsC, Option.bind_eq_some_iff] at he; obtain ⟨topo, h1, h2⟩ := he; obtain ⟨tt, rfl⟩ := bbTopoC_head h1; intros
  all_goals (try rw [switch_chains_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, topo_open, sy_cons_link, sy_link, HoonMap.toNoun_empty, HoonSet.toNoun_empty, formula27, formula28, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula30, formula32, keyBy_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, topo_open, sy_cons_link, sy_link, HoonMap.toNoun_empty, HoonSet.toNoun_empty, formula27, formula28, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula30, formula32, keyBy_link, slotLit] | (link_rw («s5/bb-topo».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s5/rev-cfg».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [HoonSet.toNoun_empty, nock_exec, *]; done))) | (link_rw («s5/switch-chains/$/^9».link lib) (first | assumption | prove_fits | rfl | (simp [listNounF_slot, listNounF_wut_cons, listNounF_wut_nil, listNounF_nil, listNounF_one, listNoun_eq_nil_any, nil_eq_listNoun_any, nock_exec, *]; done))) | (rw [h_sya]) | (rw [h_syg]) | (rw [h_syc]) | (link_rw (repBy_link lib Blob.toNoun (fun s : TreapMap Hoon.mugF Nat => HoonMap.toNoun A s) (fun p s => some (usesBlockC p.2 s)) (fun _ => True) (hr := usesC_rap blocks)) (first | rfl | trivial | (intros; trivial) | (intro p hp s s' hs h gul tr; obtain rfl := Option.some.inj h; exact «s5/switch-chains/$/^1».link lib p.1 p.2 s hl2 (by prove_fits!) (by prove_fits!) _ _ _ _ _ (by first | assumption | prove_fits! | prove_fits_door!) rfl rfl rfl rfl rfl gul tr) | (simp [HoonMap.toNoun_empty]; done))) | (link_rw (rollT_link lib A (fun m : Nat => A m) (fun o m => nexStepC m o)) (first | rfl | (intro p hp s gul tr; exact «s5/switch-chains/$/^8».link lib p s (by first | assumption | (simp [nock_exec, *]; done)) _ _ (by first | assumption | prove_fits! | prove_fits_door!) rfl rfl gul tr) | (simp [listNoun]; done))) | (link_rw («s5/switch-chains/$/^9».link lib (S := LS) fuel (0 :: tt) blocks HoonSet.empty (nexRollC ((keySetC blocks).tap.map Prod.fst)) (usesC blocks) (revCfgC blocks (syL (0 :: tt))) blocks hl2 hl1) (first | exact h2 | rfl | prove_fits! | assumption | (simp [HoonSet.toNoun_empty, topo_open]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, topo_open, sy_cons_link, sy_link, HoonMap.toNoun_empty, HoonSet.toNoun_empty, formula27, formula28, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula30, formula32, keyBy_link, slotLit]) <;> try link_simp [«s5/switch-chains/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, topo_open, sy_cons_link, sy_link, HoonMap.toNoun_empty, HoonSet.toNoun_empty, formula27, formula28, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula30, formula32, keyBy_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, topo_open, sy_cons_link, sy_link, HoonMap.toNoun_empty, HoonSet.toNoun_empty, formula27, formula28, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula30, formula32, keyBy_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, topo_open, sy_cons_link, sy_link, HoonMap.toNoun_empty, HoonSet.toNoun_empty, formula27, formula28, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula30, formula32, keyBy_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [topo_open, sy_cons_link, sy_link, HoonMap.toNoun_empty, HoonSet.toNoun_empty, formula27, formula28, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula30, formula32, keyBy_link, slotLit]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s5/bb-topo/$/^0/$/^0/$

end Gen.SwitchChains
end Link
end Formalization
