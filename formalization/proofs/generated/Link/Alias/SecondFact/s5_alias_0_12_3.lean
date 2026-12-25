import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/$/^12/$/^3/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Alias
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/alias/$/^0/$/^12/$/^3/$` knows of the context of its gate. -/
noncomputable abbrev alias_lhed_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/alias/$/^0/$/^12/$/^3/$».row.k

theorem alias_lhed_formula : store.env «s5/alias/$/^0/$/^12/$/^3/$».row.f = formula17 := bell17_formula

theorem alias_lhed_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/$/^12/$/^3/$».row.k x) :
    minkR lib gul t x formula17 = nommG lib gul t x «s5/alias/$/^0/$/^12/$/^3/$».nomm := alias_lhed_formula ▸ «s5/alias/$/^0/$/^12/$/^3/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `lhed` of `+alias`** (generated), in the call form: on its subject with the variables
`i d` any nouns that are their encodings, where the model `lensHedT` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/$/^12/$/^3».link (lib : Lib) {ctx sinfo : Noun} (i : InfoRegT FinMap) (d : Nat) (hl2 : slot? 8589934591 ctx = some Pill.layer2) (hk_sinfo : fits store (Knowledge.slotP store [true, true, false] «s5/alias/$/^0/$/^12/$/^3/$».row.k) sinfo) :
    ∀ (x_i x_d : Noun),
      fits store alias_lhed_context ctx →
      x_i = i.toNoun → x_d = (A d) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula17 (C x_i (C sinfo (C x_d ctx)))) formula17
        = some (Tone.zero (lensHedT i d).toNoun) := by
  link_no_info (
  intro x_i x_d hctx hx_i hx_d gul tr; subst hx_i hx_d; unfold lensHedT
  all_goals (try rw [alias_lhed_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/$/^12/$/^3/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, lensHedT, putInA_link, formula47, putIn_link, putInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/$/^12/$/^3/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, lensHedT, putInA_link, formula47, putIn_link, putInT_link, slotLit] | (rw [row27_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, lensHedT, putInA_link, formula47, putIn_link, putInT_link, slotLit]) <;> try link_simp [«s5/alias/$/^0/$/^12/$/^3/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, lensHedT, putInA_link, formula47, putIn_link, putInT_link, slotLit]) | link_context | link_split_if | (link_stuck [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, lensHedT, putInA_link, formula47, putIn_link, putInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, lensHedT, putInA_link, formula47, putIn_link, putInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
