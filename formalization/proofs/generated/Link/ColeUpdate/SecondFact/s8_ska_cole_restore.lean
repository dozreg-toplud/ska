import proofs.generated.Link.ColeUpdate.SecondFact.Common
import proofs.generated.Link.ColeUpdate.SecondFact.s8_ska_cole_update

/-
Table `ColeUpdate`, arm `s8/ska-cole-restore/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ska-cole-restore/$` knows of the context of its gate. -/
noncomputable abbrev ska_cole_restore_context : Knowledge := Knowledge.slotP store [true, true] «s8/ska-cole-restore/$».row.k

theorem ska_cole_restore_formula : store.env «s8/ska-cole-restore/$».row.f = formula7 := bell7_formula

theorem ska_cole_restore_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ska-cole-restore/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s8/ska-cole-restore/$».nomm := ska_cole_restore_formula ▸ «s8/ska-cole-restore/$».runs_nomm lib gul t hx

/-- **The second fact of `+ska-cole-restore`** (generated): on the gate with the sample `[lon hot]`, the Nock of the pill is `coleRestoreR`. -/
theorem «s8/ska-cole-restore».link (lib : Lib) {ctx : Noun} (hctx : fits store ska_cole_restore_context ctx) {ν : Type} (f : ν → Noun) (rt bt pd me cs va hd cl : Noun) (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit)) (code : FinMap Bell ν) (hot : FinMap Noun Unit) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ r, coleRestoreR seek core arms hot code = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C (C (C rt (C (Ana.Treap.toNoun Ana.Treap.setNoun core) (C bt (C (Ana.Treap.toNoun Ana.Treap.setNoun arms) (C pd cl))))) (C me (C (Ana.Treap.toNoun f code) (C cs (C va (C hd (Ana.Treap.toNoun Cape.toNoun seek))))))) (Ana.Treap.setNoun hot)) ctx)) formula7 = some (Tone.zero (C (C rt (C (Ana.Treap.toNoun Ana.Treap.setNoun core) (C bt (C (Ana.Treap.toNoun Ana.Treap.setNoun arms) (C (A 0) (coleMN r)))))) (C me (C (Ana.Treap.toNoun f code) (C cs (C va (C hd (Ana.Treap.toNoun Cape.toNoun seek)))))))) := by
  link_no_info (
  have h_upd := fun (r : ColeM Bell Noun) (he : coleUpdR seek core arms hot (keySetT code) ⟨Ana.Treap.empty, Ana.Treap.empty⟩ = some r) (gul : Noun) (tr : Trace) => «s8/ska-cole-update».link lib (ctx := ctx) (by prove_fits!) rt bt (A 0) me (Ana.Treap.toNoun f code) cs va hd seek core arms ⟨Ana.Treap.empty, Ana.Treap.empty⟩ (keySetT code) hot hl1 hl2 hlib r he gul tr
  rw [coleMN_empty] at h_upd
  intro r he gul tr; unfold coleRestoreR at he; intros
  all_goals (try rw [ska_cole_restore_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ska-cole-restore/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, keyByT_link, formula22, keyBy_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ska-cole-restore/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, keyByT_link, formula22, keyBy_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/ska-cole-update».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, nock_exec, *]; done))) | (link_rw (h_upd) (first | assumption)) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, keyByT_link, formula22, keyBy_link, slotLit]) <;> try link_simp [«s8/ska-cole-restore/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, keyByT_link, formula22, keyBy_link, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, keyByT_link, formula22, keyBy_link, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, keyByT_link, formula22, keyBy_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, keyByT_link, formula22, keyBy_link, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization
