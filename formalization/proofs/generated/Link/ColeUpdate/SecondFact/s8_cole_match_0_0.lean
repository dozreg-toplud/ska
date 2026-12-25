import proofs.generated.Link.ColeUpdate.SecondFact.Common
import proofs.generated.Link.ColeUpdate.SecondFact.s8_cole_match_0_0_0

/-
Table `ColeUpdate`, arm `s8/cole-match/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/cole-match/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev cole_match_template_loop_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s8/cole-match/$/^0/$/^0/$».row.k

theorem cole_match_template_loop_formula : store.env «s8/cole-match/$/^0/$/^0/$».row.f = formula1 := bell1_formula

theorem cole_match_template_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s8/cole-match/$/^0/$/^0/$».nomm := cole_match_template_loop_formula ▸ «s8/cole-match/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `template-loop` of `+cole-match`** (generated), in the call form: on its subject with the variables
`templates b seek hot path` any nouns that are their encodings, where the model `tmplsT` returns, the Nock of the pill returns its value. -/
theorem «s8/cole-match/$/^0/$/^0».link (lib : Lib) {ctx cnd tps trs arm : Noun} (templates : STree) (b : Bell) (seek : Cape) (hot : Noun) (path : Noun) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ (rs : Option Nat) (x_templates x_b x_seek x_hot x_path : Noun),
      fits store cole_match_template_loop_context ctx → tmplsT b seek hot path templates = some rs →
      x_templates = (STree.toNoun templates) → x_b = b.toNoun → x_seek = seek.toNoun → x_hot = hot → x_path = path →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C x_templates (C formula2 (C cnd (C formula3 (C (C x_b (C x_seek (C (C (C x_path tps) trs) (C arm x_hot)))) ctx)))))) formula1
        = some (Tone.zero (unitNoun A rs)) := by
  link_no_info (
  fun_induction tmplsT b seek hot path templates <;> intro rs x_templates x_b x_seek x_hot x_path hctx he hx_templates hx_b hx_seek hx_hot hx_path gul tr <;> subst hx_templates hx_b hx_seek hx_hot hx_path
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    try (have hdf : fits store cole_match_fol_loop_context ctx := by prove_fits)
    try (have h_flV := fun (axis : Nat) (h0 : 1 ≤ axis) (nst tem tps' : Noun) (gul : Noun) (tr : Trace) => «s8/cole-match/$/^0/$/^0/$/^0».link lib (ctx := ctx) (nst := nst) (tem := tem) (tps := tps') (cnd := cnd) (sek := seek.toNoun) (cor := C (C x_path tps) trs) (arm := arm) (hot := x_hot) axis Sock.void b hl1 hlib h0 _ (A 1684631414) _ hdf rfl rfl rfl gul tr)
    try (have h_flY := fun (d : Noun) (axis : Nat) (h0 : 1 ≤ axis) (nst tem tps' : Noun) (gul : Noun) (tr : Trace) => «s8/cole-match/$/^0/$/^0/$/^0».link lib (ctx := ctx) (nst := nst) (tem := tem) (tps := tps') (cnd := cnd) (sek := seek.toNoun) (cor := C (C x_path tps) trs) (arm := arm) (hot := x_hot) axis (Sock.mk Cape.yes d) b hl1 hlib h0 _ (C (A 0) d) _ hdf rfl rfl rfl gul tr)
    try (have h_flN := fun (d : Noun) (axis : Nat) (h0 : 1 ≤ axis) (nst tem tps' : Noun) (gul : Noun) (tr : Trace) => «s8/cole-match/$/^0/$/^0/$/^0».link lib (ctx := ctx) (nst := nst) (tem := tem) (tps := tps') (cnd := cnd) (sek := seek.toNoun) (cor := C (C x_path tps) trs) (arm := arm) (hot := x_hot) axis (Sock.mk Cape.no d) b hl1 hlib h0 _ (C (A 1) d) _ hdf rfl rfl rfl gul tr)
    try (have h_flG := fun (c : Cape) (d : Noun) (axis : Nat) (h0 : 1 ≤ axis) (nst tem tps' : Noun) (gul : Noun) (tr : Trace) => «s8/cole-match/$/^0/$/^0/$/^0».link lib (ctx := ctx) (nst := nst) (tem := tem) (tps := tps') (cnd := cnd) (sek := seek.toNoun) (cor := C (C x_path tps) trs) (arm := arm) (hot := x_hot) axis (Sock.mk c d) b hl1 hlib h0 _ (C c.toNoun d) _ hdf rfl rfl rfl gul tr))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [cole_match_template_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/cole-match/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, tmplR, hasInN_link, listNoun_eq_nil, nil_eq_listNoun, soJibeV_link, soJibeM_link, soHedV_link, soHedM_link, So.hed, Sock.dunno, formula14, caInt_link, formula15, caYea_link, formula16, formula17, soJibe_link, formula18, hasIn_link, hasInT_link, slotLit])
  link_rounds 120 (any_goals (first | link_simp [«s8/cole-match/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, tmplR, hasInN_link, listNoun_eq_nil, nil_eq_listNoun, soJibeV_link, soJibeM_link, soHedV_link, soHedM_link, So.hed, Sock.dunno, formula14, caInt_link, formula15, caYea_link, formula16, formula17, soJibe_link, formula18, hasIn_link, hasInT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (soHuge_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/cole-match/$/^0/$/^0/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, nock_exec, *]; done) | (first | omega | (have := pegF_pos (by assumption); omega)))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (link_huge_bind; first | (rw [soHugeV_link lib _ _ _ _ _ hnest]; cases nest) | (rw [soHugeM_link lib _ _ _ _ _ _ _ hnest]; cases nest)) | (link_rw (hasInN_link lib) (first | assumption | (obtain ⟨h1, h2⟩ := ‹Hoon.hasInF _ _ _ = some _ ∧ _›; subst h2; exact h1))) | (simp only [*, Option.bind_some, Option.map_some, Option.map_none, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, true_and, and_true, true_implies, false_implies, implies_true, ite_true, ite_false, ↓reduceIte, Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq, imp_false, not_true, not_false_eq_true, exists_eq_right, exists_eq_left, exists_const, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, ite_eq_right_iff, ite_eq_left_iff] at *) | (link_peek <;> (try link_norm [STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, tmplR, hasInN_link, listNoun_eq_nil, nil_eq_listNoun, soJibeV_link, soJibeM_link, soHedV_link, soHedM_link, So.hed, Sock.dunno, formula14, caInt_link, formula15, caYea_link, formula16, formula17, soJibe_link, formula18, hasIn_link, hasInT_link, slotLit]) <;> try link_simp [«s8/cole-match/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, tmplR, hasInN_link, listNoun_eq_nil, nil_eq_listNoun, soJibeV_link, soJibeM_link, soHedV_link, soHedM_link, So.hed, Sock.dunno, formula14, caInt_link, formula15, caYea_link, formula16, formula17, soJibe_link, formula18, hasIn_link, hasInT_link, slotLit]) | link_context | link_split_if | (link_stuck [STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, tmplR, hasInN_link, listNoun_eq_nil, nil_eq_listNoun, soJibeV_link, soJibeM_link, soHedV_link, soHedM_link, So.hed, Sock.dunno, formula14, caInt_link, formula15, caYea_link, formula16, formula17, soJibe_link, formula18, hasIn_link, hasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [STree.toNoun_nil, STree.toNoun_node, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, tmplR, hasInN_link, listNoun_eq_nil, nil_eq_listNoun, soJibeV_link, soJibeM_link, soHedV_link, soHedM_link, So.hed, Sock.dunno, formula14, caInt_link, formula15, caYea_link, formula16, formula17, soJibe_link, formula18, hasIn_link, hasInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization
