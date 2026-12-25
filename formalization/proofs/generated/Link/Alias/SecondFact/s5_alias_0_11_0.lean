import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/$/^11/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/alias/$/^0/$/^11/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev alias_ins_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true] «s5/alias/$/^0/$/^11/$/^0/$».row.k

theorem alias_ins_formula : store.env «s5/alias/$/^0/$/^11/$/^0/$».row.f = formula15 := bell15_formula

theorem alias_ins_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/$/^11/$/^0/$».row.k x) :
    minkR lib gul t x formula15 = nommG lib gul t x «s5/alias/$/^0/$/^11/$/^0/$».nomm := alias_ins_formula ▸ «s5/alias/$/^0/$/^11/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `ins` of `+alias`** (generated), in the call form: on its subject with the variables
`p args` any nouns that are their encodings, where the model `aliasInL` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/$/^11/$/^0».link (lib : Lib) {ctx snew sout sedges sbob simms sinfo spre : Noun} (info : InfoMaps) (p : Nat) (args : List (Option Nat)) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hinfo : slot? 54 ctx = some (infoMapsN info)) :
    ∀ (rs : Option (InfoRegT FinMap)) (x_p x_args : Noun),
      fits store alias_ins_context ctx → aliasInL info p args = some rs →
      x_p = (A p) → x_args = (listNoun (unitNoun A) args) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula15 (C (C x_p x_args) (C snew (C formula16 (C sout (C sedges (C sbob (C simms (C sinfo (C spre ctx)))))))))) formula15
        = some (Tone.zero (unitNoun (fun x => x.toNoun) rs)) := by
  link_no_info (
  intro rs x_p x_args hctx he hx_p hx_args gul tr; subst hx_p hx_args; unfold aliasInL at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [alias_ins_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/$/^11/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, aliasInL, formula22, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/$/^11/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, aliasInL, formula22, slotLit] | (rw [row23_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, genNoun_fold, blob_fold]; done))) | ((cases args <;> (first | (simp at he; done) | (rename_i a_ t_; cases a_ <;> (first | dsimp only at he | simp only [] at he | skip)))) <;> (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq] at he)) <;> (try (repeat link_cases_hyp)) <;> (try subst_vars)) | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, aliasInL, formula22, slotLit]) <;> try link_simp [«s5/alias/$/^0/$/^11/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, aliasInL, formula22, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, aliasInL, formula22, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, aliasInL, formula22, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
