import proofs.generated.Link.ColeUpdate.SecondFact.Common
import proofs.generated.Link.ColeUpdate.SecondFact.s8_ska_cole_update_0

/-
Table `ColeUpdate`, arm `s8/ska-cole-update/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ska-cole-update/$` knows of the context of its gate. -/
noncomputable abbrev ska_cole_update_context : Knowledge := Knowledge.slotP store [true, true] «s8/ska-cole-update/$».row.k

theorem ska_cole_update_formula : store.env «s8/ska-cole-update/$».row.f = formula6 := bell6_formula

theorem ska_cole_update_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ska-cole-update/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s8/ska-cole-update/$».nomm := ska_cole_update_formula ▸ «s8/ska-cole-update/$».runs_nomm lib gul t hx

/-- **The second fact of `+ska-cole-update`** (generated): on the gate with the sample `[lon new_bells hot]`, the Nock of the pill is `coleUpdR`. -/
theorem «s8/ska-cole-update».link (lib : Lib) {ctx : Noun} (hctx : fits store ska_cole_update_context ctx) (rt bt pd me co cs va hd : Noun) (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit)) (c : ColeM Bell Noun) (bells : FinMap Bell Unit) (hot : FinMap Noun Unit) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ r, coleUpdR seek core arms hot bells c = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C (C (C (C rt (C (Ana.Treap.toNoun Ana.Treap.setNoun core) (C bt (C (Ana.Treap.toNoun Ana.Treap.setNoun arms) (C pd (coleMN c)))))) (C me (C co (C cs (C va (C hd (Ana.Treap.toNoun Cape.toNoun seek))))))) (C (Ana.Treap.setNoun bells) (Ana.Treap.setNoun hot))) ctx)) formula6 = some (Tone.zero (C (C rt (C (Ana.Treap.toNoun Ana.Treap.setNoun core) (C bt (C (Ana.Treap.toNoun Ana.Treap.setNoun arms) (C pd (coleMN r)))))) (C me (C co (C cs (C va (C hd (Ana.Treap.toNoun Cape.toNoun seek)))))))) := by
  link_no_info (
  obtain ⟨z, hc, h11⟩ := arm_of_fits (mkStore_ok _) hctx 15 11 sockArm (by rfl) (by rfl) (by kernel_rfl)
  obtain ⟨z', hc', h10⟩ := arm_of_fits (mkStore_ok _) hctx 15 10 capeArm (by rfl) (by rfl) (by kernel_rfl)
  obtain ⟨y, hy, h_bunt⟩ := bell_bunt lib hc h11 hc' h10
  intro r he gul tr; have hr := he; unfold coleUpdR at hr; intros
  all_goals (try rw [ska_cole_update_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ska-cole-update/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, formula11, coleMN, formula8, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ska-cole-update/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, formula11, coleMN, formula8, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (repIn_link lib (toN := fun s : ColeM Bell Noun => (coleMN s)) (gf := fun (p : Bell × Unit) (s : ColeM Bell Noun) => coleStepR seek core arms hot (p.1) s) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s' hi h gul tr; exact «s8/ska-cole-update/$/^0».link lib (p.1) (s) (seek) (core) (arms) (hot) hl1 hl2 hlib s' _ _ _ _ _ _ (by prove_fits_door) h rfl rfl rfl rfl rfl rfl gul tr) | (simp [coleMN, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, flag, HoonSet.toNoun_empty]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, formula11, coleMN, formula8, slotLit]) <;> try link_simp [«s8/ska-cole-update/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, formula11, coleMN, formula8, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, formula11, coleMN, formula8, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, formula11, coleMN, formula8, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [LongSka.toNoun_mk, LongSka.toNoun_wut, LongSka.toNoun_ne_atom, LongSka.atom_ne_toNoun, Regs.toNoun_mk, formula11, coleMN, formula8, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization
