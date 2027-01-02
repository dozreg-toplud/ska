import proofs.generated.Link.Forms.SecondFact.Common

/-
Table `Forms`, arm `s6/nomm-callees/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/nomm-callees/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev nomm_callees_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/nomm-callees/$/^0/$».row.k

theorem nomm_callees_trap_formula : store.env «s6/nomm-callees/$/^0/$».row.f = formula12 := bell12_formula

theorem nomm_callees_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-callees/$/^0/$».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «s6/nomm-callees/$/^0/$».nomm := nomm_callees_trap_formula ▸ «s6/nomm-callees/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+nomm-callees`** (generated), in the call form: on its subject with the variables
`nomm out` any nouns that are their encodings, where the model `calleesInto` returns, the Nock of the pill returns its value. -/
theorem «s6/nomm-callees/$/^0».link (lib : Lib) {ctx : Noun} (nomm : Nomm) (out : FinMap Bell Unit) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ (x_nomm x_out : Noun),
      fits store nomm_callees_trap_context ctx →
      x_nomm = nomm.toNoun → x_out = (FinMap.setNoun out) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C x_out (C formula13 (C x_nomm ctx)))) formula12
        = some (Tone.zero (FinMap.setNoun (calleesInto nomm out))) := by
  link_no_info (
  fun_induction calleesInto nomm out <;> intro x_nomm x_out hctx hx_nomm hx_out gul tr <;> subst hx_nomm hx_out
  all_goals (try rw [nomm_callees_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/nomm-callees/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, putInS_link, formula43, putIn_link, putInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/nomm-callees/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, putInS_link, formula43, putIn_link, putInT_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, putInS_link, formula43, putIn_link, putInT_link, slotLit]) <;> try link_simp [«s6/nomm-callees/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, putInS_link, formula43, putIn_link, putInT_link, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, putInS_link, formula43, putIn_link, putInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, putInS_link, formula43, putIn_link, putInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
