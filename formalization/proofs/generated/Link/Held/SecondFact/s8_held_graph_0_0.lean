import proofs.generated.Link.Held.SecondFact.Common
import proofs.generated.Link.Held.SecondFact.s8_cut_held

/-
Table `Held`, arm `s8/held-graph/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/held-graph/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev held_graph_step_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true] «s8/held-graph/$/^0/$/^0/$».row.k

theorem held_graph_step_formula : store.env «s8/held-graph/$/^0/$/^0/$».row.f = formula10 := bell10_formula

theorem held_graph_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/held-graph/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «s8/held-graph/$/^0/$/^0/$».nomm := held_graph_step_formula ▸ «s8/held-graph/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+held-graph`** (generated), in the call form: on its subject with the variables
`b h f changed hel root` any nouns that are their encodings, where the model `heldStepR` returns, the Nock of the pill returns its value. -/
theorem «s8/held-graph/$/^0/$/^0».link (lib : Lib) {ctx si en tf q0 hel0 bk : Noun} (b : Bell) (h : Cape) (f : Cape) (changed : List Bell) (hel : FinMap Bell (Cape × Cape)) (root : Bell) (hl2 : slot? 8191 ctx = some Pill.layer2) (hk_tf : fits store (Knowledge.slotP store [true, true, true, true, false] «s8/held-graph/$/^0/$/^0/$».row.k) tf) :
    ∀ (x_b x_h x_f x_changed x_hel x_root : Noun),
      fits store held_graph_step_context ctx →
      x_b = b.toNoun → x_h = h.toNoun → x_f = f.toNoun → x_changed = (listNoun Bell.toNoun changed) → x_hel = (FinMap.toNoun Frame.heldNoun hel) → x_root = root.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C (C (C x_b (C x_h x_f)) (C x_changed x_hel)) (C si (C en (C tf (C q0 (C hel0 (C formula12 (C (C x_root bk) ctx))))))))) formula10
        = some (Tone.zero (C (listNoun Bell.toNoun (heldStepR root b h f changed hel).1) (FinMap.toNoun Frame.heldNoun (heldStepR root b h f changed hel).2))) := by
  link_no_info (
  intro x_b x_h x_f x_changed x_hel x_root hctx hx_b hx_h hx_f hx_changed hx_hel hx_root gul tr; subst hx_b hx_h hx_f hx_changed hx_hel hx_root; unfold heldStepR
  all_goals (
    (try (
      have h_cut_held : ∀ (old : Cape) (h : Cape) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C old.toNoun h.toNoun) ctx)) formula3
              = some (Tone.zero (Held.cutHeld old h).toNoun) :=
          fun old h gul tr => «s8/cut-held».link lib (ctx := ctx) (by prove_fits!) old h  gul tr
      skip)))
  all_goals (try rw [held_graph_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/held-graph/$/^0/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, getByB_link, putHeld_link, unitNoun_link_none, unitNoun_link_some, Frame.heldNoun, formula20, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/held-graph/$/^0/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, getByB_link, putHeld_link, unitNoun_link_none, unitNoun_link_some, Frame.heldNoun, formula20, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/cut-held».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Cape.toNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, getByB_link, putHeld_link, unitNoun_link_none, unitNoun_link_some, Frame.heldNoun, formula20, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s8/held-graph/$/^0/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula15_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, getByB_link, putHeld_link, unitNoun_link_none, unitNoun_link_some, Frame.heldNoun, formula20, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit]) | link_context | link_split_if | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, getByB_link, putHeld_link, unitNoun_link_none, unitNoun_link_some, Frame.heldNoun, formula20, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, getByB_link, putHeld_link, unitNoun_link_none, unitNoun_link_some, Frame.heldNoun, formula20, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
