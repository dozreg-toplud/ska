import proofs.generated.Link.Held.SecondFact.Common
import proofs.generated.Link.Held.SecondFact.s8_heft_sites
import proofs.generated.Link.Held.SecondFact.s8_held_graph_0_0

/-
Table `Held`, arm `s8/held-graph/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/held-graph/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev held_graph_queue_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s8/held-graph/$/^0/$».row.k

theorem held_graph_queue_formula : store.env «s8/held-graph/$/^0/$».row.f = formula11 := bell11_formula

theorem held_graph_queue_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/held-graph/$/^0/$».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «s8/held-graph/$/^0/$».nomm := held_graph_queue_formula ▸ «s8/held-graph/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `queue` of `+held-graph`** (generated), in the call form: on its subject with the variables
`q hel root baked` any nouns that are their encodings, where the model `heldLoopR` returns, the Nock of the pill returns its value. -/
theorem «s8/held-graph/$/^0».link (lib : Lib) {ctx : Noun} (n : Nat) (root : Bell) (baked : FinMap Bell (SkaModel.Bake.VarEntry FinMap)) (q : List Bell) (hel : FinMap Bell (Cape × Cape)) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) :
    ∀ (rs : FinMap Bell (Cape × Cape)) (x_q x_hel x_root x_baked : Noun),
      fits store held_graph_queue_context ctx → heldLoopR root baked n q hel = some rs →
      x_q = (listNoun Bell.toNoun q) → x_hel = (FinMap.toNoun Frame.heldNoun hel) → x_root = root.toNoun → x_baked = (FinMap.toNoun bakedNoun baked) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula11 (C x_q (C x_hel (C formula12 (C (C x_root x_baked) ctx))))) formula11
        = some (Tone.zero (FinMap.toNoun Frame.heldNoun rs)) := by
  link_no_info (
  fun_induction heldLoopR root baked n q hel <;> intro rs x_q x_hel x_root x_baked hctx he hx_q hx_hel hx_root hx_baked gul tr <;> subst hx_q hx_hel hx_root hx_baked
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    all_goals (obtain ⟨z, hc, h11⟩ := arm_of_fits (mkStore_ok _) hctx 15 23 sockArm (by rfl) (by rfl) (by kernel_rfl))
    all_goals (obtain ⟨z', hc', h10⟩ := arm_of_fits (mkStore_ok _) hctx 15 22 capeArm (by rfl) (by rfl) (by kernel_rfl))
    all_goals (obtain ⟨y, hy, h_bunt⟩ := bell_bunt lib hc h11 hc' h10)
    all_goals (have h_cape : ∀ (s : Noun) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C (A 1) s)) formula14 = some (Tone.zero (A 1)) := (by rw [show formula14 = capeForm from by kernel_rfl]; exact capeBunt_run lib))
    all_goals (have h_list : ∀ (s : Noun) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C (A 0) s)) formula16 = some (Tone.zero (A 0)) := (by rw [show formula16 = listForm Pill.nhf238d0d84185 from by kernel_rfl]; exact listBunt_run lib _)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [held_graph_queue_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/held-graph/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gutByB_link, gutHeld_enc, SkaModel.Ana.Treap.gut, unitNoun_link_none, unitNoun_link_some, bakedNoun, hy, hc, h_bunt, h_cape, h_list, formula17, formula18, getBy_link, getByT_link, formula15, formula19, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula20, weld_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/held-graph/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gutByB_link, gutHeld_enc, SkaModel.Ana.Treap.gut, unitNoun_link_none, unitNoun_link_some, bakedNoun, hy, hc, h_bunt, h_cape, h_list, formula17, formula18, getBy_link, getByT_link, formula15, formula19, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula20, weld_link, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/heft-sites».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (link_rw (rollT_link lib (pn := fun (p : Bell × Cape × Cape) => (C (p.1).toNoun (C (p.2.1).toNoun (p.2.2).toNoun))) (toN := fun s : List Bell × FinMap Bell (Cape × Cape) => (C (listNoun Bell.toNoun s.1) (FinMap.toNoun Frame.heldNoun s.2))) (f := fun (p : Bell × Cape × Cape) (s : List Bell × FinMap Bell (Cape × Cape)) => heldStepR root (p.1) (p.2.1) (p.2.2) (s.1) (s.2))) (first | assumption | rfl | (intro p hp s gul tr; exact «s8/held-graph/$/^0/$/^0».link lib (p.1) (p.2.1) (p.2.2) (s.1) (s.2) (root) hl2 (by prove_fits!) _ _ _ _ _ _ (by prove_fits_door) rfl rfl rfl rfl rfl rfl gul tr) | (simp [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, flag, HoonSet.toNoun_empty]; done))) | (link_rw (rollHeld_link lib (pn := fun (p : Bell × Cape × Cape) => (C (p.1).toNoun (C (p.2.1).toNoun (p.2.2).toNoun))) (toN := fun s : List Bell × FinMap Bell (Cape × Cape) => (C (listNoun Bell.toNoun s.1) (FinMap.toNoun Frame.heldNoun s.2))) (f := fun (p : Bell × Cape × Cape) (s : List Bell × FinMap Bell (Cape × Cape)) => heldStepR root (p.1) (p.2.1) (p.2.2) (s.1) (s.2))) (first | rfl | (intro p hp s gul tr; exact «s8/held-graph/$/^0/$/^0».link lib (p.1) (p.2.1) (p.2.2) (s.1) (s.2) root hl2 (by prove_fits!) _ _ _ _ _ _ (by prove_fits!) rfl rfl rfl rfl rfl rfl gul tr))) | (link_peek <;> (try link_norm [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gutByB_link, gutHeld_enc, SkaModel.Ana.Treap.gut, unitNoun_link_none, unitNoun_link_some, bakedNoun, hy, hc, h_bunt, h_cape, h_list, formula17, formula18, getBy_link, getByT_link, formula15, formula19, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula20, weld_link, slotLit]) <;> try link_simp [«s8/held-graph/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gutByB_link, gutHeld_enc, SkaModel.Ana.Treap.gut, unitNoun_link_none, unitNoun_link_some, bakedNoun, hy, hc, h_bunt, h_cape, h_list, formula17, formula18, getBy_link, getByT_link, formula15, formula19, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula20, weld_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gutByB_link, gutHeld_enc, SkaModel.Ana.Treap.gut, unitNoun_link_none, unitNoun_link_some, bakedNoun, hy, hc, h_bunt, h_cape, h_list, formula17, formula18, getBy_link, getByT_link, formula15, formula19, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula20, weld_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, getByB_link, gutByB_link, gutHeld_enc, SkaModel.Ana.Treap.gut, unitNoun_link_none, unitNoun_link_some, bakedNoun, hy, hc, h_bunt, h_cape, h_list, formula17, formula18, getBy_link, getByT_link, formula15, formula19, gutBy_link, gutByT_link, gut_enc, gutT_enc, formula20, weld_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
