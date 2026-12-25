import proofs.generated.Link.Inlined.SecondFact.Common

/-
Table `Inlined`, arm `s6/nomm-size/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inlined
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/nomm-size/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev nomm_size_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s6/nomm-size/$/^0/$».row.k

theorem nomm_size_trap_formula : store.env «s6/nomm-size/$/^0/$».row.f = formula0 := bell0_formula

theorem nomm_size_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-size/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/nomm-size/$/^0/$».nomm := nomm_size_trap_formula ▸ «s6/nomm-size/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+nomm-size`** (generated), in the call form: on its subject with the variables
`nomm n` any nouns that are their encodings, where the model `Total.nommSizeGo` returns, the Nock of the pill returns its value. -/
theorem «s6/nomm-size/$/^0».link (lib : Lib) {ctx : Noun} (nomm : Nomm) (n : Nat) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (x_nomm x_n : Noun),
      fits store nomm_size_trap_context ctx →
      x_nomm = nomm.toNoun → x_n = (A n) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C x_n (C formula1 (C x_nomm ctx)))) formula0
        = some (Tone.zero (A (Total.nommSizeGo nomm n))) := by
  link_no_info (
  fun_induction Total.nommSizeGo nomm n <;> intro x_nomm x_n hctx hx_nomm hx_n gul tr <;> subst hx_nomm hx_n
  all_goals (
    try (simp only [Total.inlineMax] at *))
  all_goals (try rw [nomm_size_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/nomm-size/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Total.inlineMax, formula8, gth_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/nomm-size/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Total.inlineMax, formula8, gth_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Total.inlineMax, formula8, gth_link, slotLit]) <;> try link_simp [«s6/nomm-size/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Total.inlineMax, formula8, gth_link, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Total.inlineMax, formula8, gth_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Total.inlineMax, formula8, gth_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Inlined
end Link
end Formalization
