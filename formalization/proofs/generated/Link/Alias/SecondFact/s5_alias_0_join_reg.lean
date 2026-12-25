import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/join-reg/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/alias/$/^0/join-reg/$` knows of the context of its gate. -/
noncomputable abbrev join_reg_context : Knowledge := Knowledge.slotP store [true, true] «s5/alias/$/^0/join-reg/$».row.k

theorem join_reg_formula : store.env «s5/alias/$/^0/join-reg/$».row.f = formula3 := bell3_formula

theorem join_reg_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/join-reg/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s5/alias/$/^0/join-reg/$».nomm := join_reg_formula ▸ «s5/alias/$/^0/join-reg/$».runs_nomm lib gul t hx

/-- **The second fact of `+join-reg`** (generated): on the gate with the sample `[a b]`, the Nock of the pill is `joinRegT`. -/
theorem «s5/alias/$/^0/join-reg».link (lib : Lib) {ctx : Noun} (hctx : fits store join_reg_context ctx) (a : InfoRegT FinMap) (b : InfoRegT FinMap) (hl2 : slot? 2097151 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C a.toNoun b.toNoun) ctx)) formula3
      = some (Tone.zero (joinRegT a b).toNoun) := by
  link_no_info (
  unfold joinRegT; intros
  all_goals (try link_norm [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, joinRegT, InfoRegT.loobImm, intInA_link, slotLit])
  all_goals (try rw [join_reg_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/join-reg/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, joinRegT, InfoRegT.loobImm, intInA_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/join-reg/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, joinRegT, InfoRegT.loobImm, intInA_link, slotLit] | (rw [row27_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (refine tbind_pair_of ?_ ?_) | (first | (exact intInA_link lib _ _ _ _) | (erw [intInA_link lib])) | (first | (subst ‹A 0 = _›) | (subst ‹A 1 = _›)) | (link_peek <;> (try link_norm [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, joinRegT, InfoRegT.loobImm, intInA_link, slotLit]) <;> try link_simp [«s5/alias/$/^0/join-reg/$».nomm, «row27/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula27_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, joinRegT, InfoRegT.loobImm, intInA_link, slotLit]) | link_context | link_split_if | (link_stuck [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, joinRegT, InfoRegT.loobImm, intInA_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, unitNoun_A_eq, unitNoun_n_eq, joinRegT, InfoRegT.loobImm, intInA_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
