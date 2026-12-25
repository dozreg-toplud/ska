import proofs.generated.Link.ColeUpdate.SecondFact.Common
import proofs.generated.Link.ColeUpdate.SecondFact.s8_cole_match_0_0

/-
Table `ColeUpdate`, arm `s8/cole-match/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/cole-match/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev cole_match_path_loop_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s8/cole-match/$/^0/$».row.k

theorem cole_match_path_loop_formula : store.env «s8/cole-match/$/^0/$».row.f = formula2 := bell2_formula

theorem cole_match_path_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s8/cole-match/$/^0/$».nomm := cole_match_path_loop_formula ▸ «s8/cole-match/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `path-loop` of `+cole-match`** (generated), in the call form: on its subject with the variables
`core cands b seek hot` any nouns that are their encodings, where the model `pathsT` returns, the Nock of the pill returns its value. -/
theorem «s8/cole-match/$/^0».link (lib : Lib) {ctx arm : Noun} (core : PTree) (cands : Noun) (b : Bell) (seek : Cape) (hot : Noun) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ (rs : Option Noun) (x_core x_cands x_b x_seek x_hot : Noun),
      fits store cole_match_path_loop_context ctx → pathsT b seek hot cands core = some rs →
      x_core = (PTree.toNoun core) → x_cands = cands → x_b = b.toNoun → x_seek = seek.toNoun → x_hot = hot →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C x_cands (C formula3 (C (C x_b (C x_seek (C x_core (C arm x_hot)))) ctx)))) formula2
        = some (Tone.zero (unitNoun id rs)) := by
  link_no_info (
  fun_induction pathsT b seek hot cands core <;> intro rs x_core x_cands x_b x_seek x_hot hctx he hx_core hx_cands hx_b hx_seek hx_hot gul tr <;> subst hx_core hx_cands hx_b hx_seek hx_hot
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    try (have hden : fits store cole_match_template_loop_context ctx := by prove_fits)
    try (have h_tl := fun (templates : STree) (path tps trs : Noun) (rs : Option Nat) (he : tmplsT b seek x_hot path templates = some rs) (gul : Noun) (tr : Trace) => «s8/cole-match/$/^0/$/^0».link lib (ctx := ctx) (cnd := x_cands) (tps := tps) (trs := trs) (arm := arm) templates b seek x_hot path hl1 hl2 hlib rs _ _ _ _ _ hden he rfl rfl rfl rfl rfl gul tr))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [cole_match_path_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/cole-match/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, hasInN_link, id, unitNoun, wut_cell, wut_atom, formula18, hasIn_link, hasInT_link, slotLit])
  link_rounds 120 (any_goals (first | link_simp [«s8/cole-match/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, hasInN_link, id, unitNoun, wut_cell, wut_atom, formula18, hasIn_link, hasInT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/cole-match/$/^0/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (simp only [nock_exec]) | (link_rec (first | assumption | rfl | prove_fits)) | (simp only [*, Option.bind_some, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, true_implies, false_implies, ite_true, ite_false, ↓reduceIte, Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq, imp_false, not_true, not_false_eq_true, exists_eq_right, exists_eq_left, ite_eq_right_iff, ite_eq_left_iff] at *) | (link_peek <;> (try link_norm [PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, hasInN_link, id, unitNoun, wut_cell, wut_atom, formula18, hasIn_link, hasInT_link, slotLit]) <;> try link_simp [«s8/cole-match/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, hasInN_link, id, unitNoun, wut_cell, wut_atom, formula18, hasIn_link, hasInT_link, slotLit]) | link_context | link_split_if | (link_stuck [PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, hasInN_link, id, unitNoun, wut_cell, wut_atom, formula18, hasIn_link, hasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [PTree.toNoun_nil, PTree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, hasInN_link, id, unitNoun, wut_cell, wut_atom, formula18, hasIn_link, hasInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization
