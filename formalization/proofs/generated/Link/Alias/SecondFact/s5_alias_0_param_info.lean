import proofs.generated.Link.Alias.SecondFact.Common
import proofs.generated.Link.Alias.SecondFact.s5_alias_0_param_info_0

/-
Table `Alias`, arm `s5/alias/$/^0/param-info/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/alias/$/^0/param-info/$` knows of the context of its gate. -/
noncomputable abbrev param_info_context : Knowledge := Knowledge.slotP store [true, true] «s5/alias/$/^0/param-info/$».row.k

theorem param_info_formula : store.env «s5/alias/$/^0/param-info/$».row.f = formula5 := bell5_formula

theorem param_info_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/param-info/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s5/alias/$/^0/param-info/$».nomm := param_info_formula ▸ «s5/alias/$/^0/param-info/$».runs_nomm lib gul t hx

/-- **The second fact of `+param-info`** (generated): on the gate with the sample `[ins]`, the Nock of the pill is `paramInfoT`. -/
theorem «s5/alias/$/^0/param-info».link (lib : Lib) {ctx : Noun} (hctx : fits store param_info_context ctx) (ins : List (Option (InfoRegT FinMap))) (hl2 : slot? 2097151 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (listNoun (unitNoun (fun x => x.toNoun)) ins) ctx)) formula5
      = some (Tone.zero (paramInfoT ins).toNoun) := by
  link_no_info (
  unfold paramInfoT; intro gul tr; rw [haveOf_eq]; generalize hh : haveOf ins = hv; cases hv; intros
  all_goals (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link, formula38, formula39, lent_link, slotLit])
  all_goals (try rw [param_info_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/param-info/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link, formula38, formula39, lent_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/param-info/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link, formula38, formula39, lent_link, slotLit] | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (rw [haveOf_eq, hh]) | (link_rw (murn_link lib (unitNoun (fun x : InfoRegT FinMap => x.toNoun)) (fun x : InfoRegT FinMap => x.toNoun) id) (first | rfl | (intro x _ gul tr; link_simp [slotLit]; done) | (intro x _ gul tr; cases x <;> link_simp [slotLit, unitNoun_link_none, unitNoun_link_some] <;> rfl))) | (link_rw (rollT_link lib (fun (p : InfoRegT FinMap) => p.toNoun) (fun s : InfoRegT FinMap => s.toNoun) (fun p s => joinRegT p s)) (first | rfl | (intro p hp s gul tr; exact «s5/alias/$/^0/param-info/$/^0».link lib p s hl2 _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) rfl rfl gul tr) | (simp [listNoun]; done))) | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link, formula38, formula39, lent_link, slotLit]) <;> try link_simp [«s5/alias/$/^0/param-info/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link, formula38, formula39, lent_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link, formula38, formula39, lent_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link, formula38, formula39, lent_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
