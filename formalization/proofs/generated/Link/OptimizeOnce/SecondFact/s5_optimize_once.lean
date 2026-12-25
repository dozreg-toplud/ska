import proofs.generated.Link.OptimizeOnce.SecondFact.Common
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_bb_topo
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_rev_cfg
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_remove_hops
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_remove_useless_branching
import proofs.generated.Link.OptimizeOnce.SecondFact.s5_optimize_once_0

/-
Table `OptimizeOnce`, arm `s5/optimize-once/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/optimize-once/$` knows of the context of its gate. -/
noncomputable abbrev optimize_once_context : Knowledge := Knowledge.slotP store [true, true] «s5/optimize-once/$».row.k

theorem optimize_once_formula : store.env «s5/optimize-once/$».row.f = formula13 := bell13_formula

theorem optimize_once_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize-once/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s5/optimize-once/$».nomm := optimize_once_formula ▸ «s5/optimize-once/$».runs_nomm lib gul t hx

/-- **The second fact of `+optimize-once`** (generated): on the gate with the sample `[s]`, the Nock of the pill is `optOnceG`. -/
theorem «s5/optimize-once».link (lib : Lib) {ctx : Noun} (hctx : fits store optimize_once_context ctx) (mid : BlM → Option (Bool × BlM)) (ali : Nat → BlM → RevM → List Nat → Option (Bool × BlM)) (tri : BlM → List Nat → RevM → Option BlM) (dea : BlM → List Nat → Option BlM) (fuel : Nat) (s : Straight (TreapMap Hoon.mugF)) (hl2 : slot? 131071 ctx = some Pill.layer2) (h_mid : ∀ (b : BlM) (r : Bool × BlM), mid b = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula15 (C (HoonMap.toNoun Blob.toNoun b) ctx)) formula15 = some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2)))) (h_ali : ∀ (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat) (r : Bool × BlM), ali k b rev topo = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula21 (C (C (A k) (C (HoonMap.toNoun Blob.toNoun b) (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo)))) ctx)) formula21 = some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2)))) (h_tri : ∀ (b : BlM) (topo : List Nat) (rev : RevM) (r : BlM), tri b topo rev = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula19 (C (C (HoonMap.toNoun Blob.toNoun b) (C (listNoun A topo) (HoonMap.toNoun (listNoun A) rev))) ctx)) formula19 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) (h_dea : ∀ (b : BlM) (l : List Nat) (r : BlM), dea b l = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula17 (C (C (HoonMap.toNoun Blob.toNoun b) (listNoun A l)) ctx)) formula17 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) :
    ∀ r, optOnceG mid ali tri dea fuel s = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C s.toNoun ctx)) formula13 = some (Tone.zero (C (flag r.1) r.2.toNoun)) := by
  link_no_info (
  have h_sya := fun (gul : Noun) (tr : Trace) => (show minkR lib gul tr Pill.layer2 formula16 = some (Tone.zero (C formula14 (C syBunt (C nlBat Pill.layer2)))) from syArm_link lib gul tr)
  have h_syg := fun (l : List Nat) (B gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula14 (C (listNoun A l) (C B Pill.layer2))) formula14 = some (Tone.zero (HoonSet.toNoun (syL l))) from syGate_link lib l B gul tr)
  have h_syc := fun (o : Nat) (l : List Nat) (B gul : Noun) (tr : Trace) => (show minkR lib gul tr (C formula14 (C (C (A o) (listNoun A l)) (C B Pill.layer2))) formula14 = some (Tone.zero (HoonSet.toNoun (syL (o :: l)))) from syGate_link lib (o :: l) B gul tr)
  (try (
    have h_rev_cfg : ∀ (blocks : TreapMap Hoon.mugF Blob) (topo_set : S) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (HoonMap.toNoun Blob.toNoun blocks) (HoonSet.toNoun topo_set)) ctx)) formula5
            = some (Tone.zero (HoonMap.toNoun (listNoun A) (revCfgC blocks topo_set))) :=
        fun blocks topo_set gul tr => «s5/rev-cfg».link lib (ctx := ctx) (by prove_fits!) blocks topo_set (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [HoonMap.toNoun_empty] at h_rev_cfg)
    skip))
  intro r he gul tr; obtain ⟨nd, na, bl⟩ := s; obtain ⟨tt, topo, rev, b1, f, b2, bt, bd, c1, b3, c2, b4, c3, b5, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩ := optOnceG_cases mid ali tri dea fuel he; clear he; intros
  all_goals (try rw [optimize_once_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/optimize-once/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, topo_open, sy_cons_link, sy_link, formula18, flop_link, formula20, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/optimize-once/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, topo_open, sy_cons_link, sy_link, formula18, flop_link, formula20, slotLit] | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/bb-topo».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s5/rev-cfg».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [HoonSet.toNoun_empty, nock_exec, *]; done))) | (link_rw («s5/remove-hops».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [listNoun, nock_exec, *]; done))) | (link_rw («s5/remove-useless-branching».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s5/optimize-once/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, nock_exec, *]; done))) | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (rw [h_sya]) | (rw [h_syg]) | (rw [h_syc]) | (link_rw (skim_link lib (pn := A) (p := fun o => (HoonMap.get b2 o).isSome)) (first | rfl | (intro x hx gul tr; exact hasBy_link lib Blob.toNoun b2 x gul tr))) | (link_rw (h_ali) (first | assumption)) | (link_rw (h_tri) (first | assumption)) | (link_rw (h_dea) (first | assumption)) | (link_rw (h_mid) (first | assumption)) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, topo_open, sy_cons_link, sy_link, formula18, flop_link, formula20, slotLit]) <;> try link_simp [«s5/optimize-once/$».nomm, «row42/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula14_fold, formula15_fold, formula16_fold, formula13_fold, formula17_fold, formula19_fold, formula21_fold, formula42_fold, formula2_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, topo_open, sy_cons_link, sy_link, formula18, flop_link, formula20, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, topo_open, sy_cons_link, sy_link, formula18, flop_link, formula20, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, topo_open, sy_cons_link, sy_link, formula18, flop_link, formula20, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, topo_open, sy_cons_link, sy_link, formula18, flop_link, formula20, slotLit]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s5/bb-topo/$/^0/$/^0/$ s5/optimize-once/$/^0/$ s5/optimize-once/$

end Gen.OptimizeOnce
end Link
end Formalization
