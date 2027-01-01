import proofs.generated.Link.Held.SecondFact.Common
import proofs.generated.Link.Held.SecondFact.s8_held_graph_0

/-
Table `Held`, arm `s8/held-graph/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Held
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/held-graph/$` knows of the context of its gate. -/
noncomputable abbrev held_graph_context : Knowledge := Knowledge.slotP store [true, true] «s8/held-graph/$».row.k

theorem held_graph_formula : store.env «s8/held-graph/$».row.f = formula12 := bell12_formula

theorem held_graph_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/held-graph/$».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «s8/held-graph/$».nomm := held_graph_formula ▸ «s8/held-graph/$».runs_nomm lib gul t hx

/-- **The second fact of `+held-graph`** (generated): on the gate with the sample `[root baked]`, the Nock of the pill is `Held.heldGraph`. -/
theorem «s8/held-graph».link (lib : Lib) {ctx : Noun} (hctx : fits store held_graph_context ctx) (n : Nat) (root : Bell) (baked : FinMap Bell (SkaModel.Bake.VarEntry FinMap)) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) :
    ∀ r, Held.heldGraph root baked n = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C (C root.toNoun (FinMap.toNoun bakedNoun baked)) ctx)) formula12 = some (Tone.zero (FinMap.toNoun Frame.heldNoun r)) := by
  link_no_info (
  intro r he gul tr; rw [Held.heldGraph, heldLoopR_eq] at he; have h := fun gul tr => «s8/held-graph/$/^0».link lib (ctx := ctx) n root baked [root] _ hl1 hl2 r _ _ _ _ (by prove_fits) he rfl (held0_noun root).symm rfl rfl gul tr; simp only [listNoun] at h; clear he; intros
  all_goals (try rw [held_graph_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/held-graph/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/held-graph/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/held-graph/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit]) <;> try link_simp [«s8/held-graph/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
