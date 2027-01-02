import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_nomm_callees_0

/-
Table `Forms`, arm `s6/nomm-callees/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Forms
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/nomm-callees/$` knows of the context of its gate. -/
noncomputable abbrev nomm_callees_context : Knowledge := Knowledge.slotP store [true, true] «s6/nomm-callees/$».row.k

theorem nomm_callees_formula : store.env «s6/nomm-callees/$».row.f = formula13 := bell13_formula

theorem nomm_callees_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-callees/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s6/nomm-callees/$».nomm := nomm_callees_formula ▸ «s6/nomm-callees/$».runs_nomm lib gul t hx

/-- **The second fact of `+nomm-callees`** (generated): on the gate with the sample `[nomm]`, the Nock of the pill is `nommCalleesS`. -/
theorem «s6/nomm-callees».link (lib : Lib) {ctx : Noun} (hctx : fits store nomm_callees_context ctx) (nomm : Nomm) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C nomm.toNoun ctx)) formula13
      = some (Tone.zero (FinMap.setNoun (nommCalleesS nomm))) := by
  link_no_info (
  unfold nommCalleesS; intros
  all_goals (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit])
  all_goals (try rw [nomm_callees_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/nomm-callees/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/nomm-callees/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit] | (link_rw («s6/nomm-callees/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, nock_exec, *]; done))) | (exact «s6/nomm-callees/$/^0».link lib nomm Ana.Treap.empty hl2 _ _ (by prove_fits!) rfl setEmpty_noun _ _) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit]) <;> try link_simp [«s6/nomm-callees/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
