import proofs.generated.Link.ColeUpdate.SecondFact.Common
import proofs.generated.Link.ColeUpdate.SecondFact.s8_cole_match
import proofs.generated.Link.ColeUpdate.SecondFact.s8_cole_put

/-
Table `ColeUpdate`, arm `s8/ska-cole-update/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ska-cole-update/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev ska_cole_update_step_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s8/ska-cole-update/$/^0/$».row.k

theorem ska_cole_update_step_formula : store.env «s8/ska-cole-update/$/^0/$».row.f = formula5 := bell5_formula

theorem ska_cole_update_step_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ska-cole-update/$/^0/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s8/ska-cole-update/$/^0/$».nomm := ska_cole_update_step_formula ▸ «s8/ska-cole-update/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `step` of `+ska-cole-update`** (generated), in the call form: on its subject with the variables
`b c seek core arms hot` any nouns that are their encodings, where the model `coleStepR` returns, the Nock of the pill returns its value. -/
theorem «s8/ska-cole-update/$/^0».link (lib : Lib) {ctx rt bt pd cl me co cs va hd bs : Noun} (b : Bell) (c : ColeM Bell Noun) (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ (rs : ColeM Bell Noun) (x_b x_c x_seek x_core x_arms x_hot : Noun),
      fits store ska_cole_update_step_context ctx → coleStepR seek core arms hot b c = some rs →
      x_b = b.toNoun → x_c = (coleMN c) → x_seek = (Ana.Treap.toNoun Cape.toNoun seek) → x_core = (Ana.Treap.toNoun Ana.Treap.setNoun core) → x_arms = (Ana.Treap.toNoun Ana.Treap.setNoun arms) → x_hot = (Ana.Treap.setNoun hot) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C x_b x_c) (C formula6 (C (C (C (C rt (C x_core (C bt (C x_arms (C pd cl))))) (C me (C co (C cs (C va (C hd x_seek)))))) (C bs x_hot)) ctx)))) formula5
        = some (Tone.zero (coleMN rs)) := by
  link_no_info (
  intro rs x_b x_c x_seek x_core x_arms x_hot hctx he hx_b hx_c hx_seek hx_core hx_arms hx_hot gul tr; subst hx_b hx_c hx_seek hx_core hx_arms hx_hot; unfold coleStepR at he
  all_goals (
    (try (
      have h_cole_put : ∀ (b : Bell) (r : Noun) (call : FinMap Bell Noun) (back : FinMap Noun (FinMap Bell Unit)) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (C b.toNoun (C r (C (Ana.Treap.toNoun id call) (Ana.Treap.toNoun Ana.Treap.setNoun back)))) ctx)) formula4
              = some (Tone.zero (C (Ana.Treap.toNoun id (colePutM b r ⟨call, back⟩).call) (Ana.Treap.toNoun Ana.Treap.setNoun (colePutM b r ⟨call, back⟩).back))) :=
          fun b r call back gul tr => «s8/cole-put».link lib (ctx := ctx) (by prove_fits!) b r call back (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [putRing_link, juPutRing_link] at h_cole_put)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [ska_cole_update_step_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ska-cole-update/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, coleMN, unitNoun_link_none, unitNoun_link_some, formula21, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ska-cole-update/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, coleMN, unitNoun_link_none, unitNoun_link_some, formula21, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/cole-match».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done) | (exact (PTree.ofMap_toNoun _).symm))) | (link_rw («s8/cole-put».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, coleMN, genNoun_fold, blob_fold]; done))) | (link_rw (gotBy_bell lib) (first | assumption)) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, coleMN, unitNoun_link_none, unitNoun_link_some, formula21, slotLit]) <;> try link_simp [«s8/ska-cole-update/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, coleMN, unitNoun_link_none, unitNoun_link_some, formula21, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, coleMN, unitNoun_link_none, unitNoun_link_some, formula21, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, coleMN, unitNoun_link_none, unitNoun_link_some, formula21, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization
