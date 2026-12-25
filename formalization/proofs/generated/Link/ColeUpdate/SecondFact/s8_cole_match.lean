import proofs.generated.Link.ColeUpdate.SecondFact.Common
import proofs.generated.Link.ColeUpdate.SecondFact.s8_cole_match_0

/-
Table `ColeUpdate`, arm `s8/cole-match/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.ColeUpdate
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/cole-match/$` knows of the context of its gate. -/
noncomputable abbrev cole_match_context : Knowledge := Knowledge.slotP store [true, true] «s8/cole-match/$».row.k

theorem cole_match_formula : store.env «s8/cole-match/$».row.f = formula3 := bell3_formula

theorem cole_match_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s8/cole-match/$».nomm := cole_match_formula ▸ «s8/cole-match/$».runs_nomm lib gul t hx

/-- **The second fact of `+cole-match`** (generated): on the gate with the sample `[b seek core arms hot]`, the Nock of the pill is `coleMatchR`. -/
theorem «s8/cole-match».link (lib : Lib) {ctx : Noun} (hctx : fits store cole_match_context ctx) (b : Bell) (seek : Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ r, coleMatchR b seek core arms hot = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C b.toNoun (C seek.toNoun (C (Ana.Treap.toNoun Ana.Treap.setNoun core) (C (Ana.Treap.toNoun Ana.Treap.setNoun arms) (Ana.Treap.setNoun hot))))) ctx)) formula3 = some (Tone.zero (unitNoun id r)) := by
  link_no_info (
  try (have h_pl := fun (rs : Option Noun) (he : pathsT b seek (Ana.Treap.setNoun hot) (Ana.Treap.setNoun (getJuB arms b.fol)) (PTree.ofMap core) = some rs) (gul : Noun) (tr : Trace) => «s8/cole-match/$/^0».link lib (ctx := ctx) (arm := Ana.Treap.toNoun Ana.Treap.setNoun arms) (PTree.ofMap core) (Ana.Treap.setNoun (getJuB arms b.fol)) b seek (Ana.Treap.setNoun hot) hl1 hl2 hlib rs (Ana.Treap.toNoun Ana.Treap.setNoun core) _ _ _ _ (by prove_fits) he (PTree.ofMap_toNoun core).symm rfl rfl rfl rfl gul tr)
  unfold coleMatchR; intro r he gul tr
  all_goals (try rw [cole_match_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/cole-match/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getJuN_link, unitNoun, setNoun_a0_flip, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/cole-match/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getJuN_link, unitNoun, setNoun_a0_flip, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/cole-match/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getJuN_link, unitNoun, setNoun_a0_flip, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]) <;> try link_simp [«s8/cole-match/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getJuN_link, unitNoun, setNoun_a0_flip, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getJuN_link, unitNoun, setNoun_a0_flip, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getJuN_link, unitNoun, setNoun_a0_flip, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getJuN_link, unitNoun, setNoun_a0_flip, formula10, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization
