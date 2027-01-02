import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_chain_cape_0_0

/-
Table `Ev`, arm `s8/chain-cape/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ev
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/chain-cape/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev chain_cape_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s8/chain-cape/$/^0/$».row.k

theorem chain_cape_trap_formula : store.env «s8/chain-cape/$/^0/$».row.f = formula16 := bell16_formula

theorem chain_cape_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/chain-cape/$/^0/$».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «s8/chain-cape/$/^0/$».nomm := chain_cape_trap_formula ▸ «s8/chain-cape/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+chain-cape`** (generated), in the call form: on its subject with the variables
`bc bd bad bat reg paz` any nouns that are their encodings, where the model `chainPathsK` returns, the Nock of the pill returns its value. -/
theorem «s8/chain-cape/$/^0».link (lib : Lib) {ctx : Noun} (bc : Cape) (bd bad bat : Noun) (reg : Total.Regs) (paz : List Total.Pax) (hl2 : slot? 8191 ctx = some Pill.layer2) :
    ∀ (rs : Option Cape) (x_bc x_bd x_bad x_bat x_reg x_paz : Noun),
      fits store chain_cape_trap_context ctx → chainPathsK (regsTems reg) (Sock.mk bc bd) paz = some rs →
      x_bc = bc.toNoun → x_bd = bd → x_bad = bad → x_bat = bat → x_reg = reg.toNoun → x_paz = (listNoun Total.Pax.toNoun paz) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C x_paz (C x_bad (C x_bat (C formula17 (C (C (C x_bc x_bd) x_reg) ctx)))))) formula16
        = some (Tone.zero (unitNoun Cape.toNoun rs)) := by
  link_no_info (
  fun_induction chainPathsK (regsTems reg) (Sock.mk bc bd) paz <;> intro rs x_bc x_bd x_bad x_bat x_reg x_paz hctx he hx_bc hx_bd hx_bad hx_bat hx_reg hx_paz gul tr <;> subst hx_bc hx_bd hx_bad hx_bat hx_reg hx_paz
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    try (rename Total.Pax => p_; rename List Total.Pax => l_))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [chain_cape_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/chain-cape/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Cape.toNoun, Regs.toNoun_mk, listNoun, regs_open, getCore_link, tems_list, unitNoun_link_none, unitNoun_link_some, formula42, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula61, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/chain-cape/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Cape.toNoun, Regs.toNoun_mk, listNoun, regs_open, getCore_link, tems_list, unitNoun_link_none, unitNoun_link_some, formula42, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula61, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Cape.toNoun, Regs.toNoun_mk, listNoun, genNoun_fold, blob_fold]; done))) | (link_rw («s8/chain-cape/$/^0/$/^0».link lib (chainPathsK (regsTems reg) (Sock.mk bc x_bd) l_) bc x_bd x_bad x_bat _ p_ l_ (regsTems reg p_) (fun r hr gul tr => by link_rec (first | assumption | prove_fits_door | rfl); rfl)) (first | assumption | prove_fits | rfl)) | (link_peek <;> (try link_norm [Cape.toNoun, Regs.toNoun_mk, listNoun, regs_open, getCore_link, tems_list, unitNoun_link_none, unitNoun_link_some, formula42, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula61, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit]) <;> try link_simp [«s8/chain-cape/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Cape.toNoun, Regs.toNoun_mk, listNoun, regs_open, getCore_link, tems_list, unitNoun_link_none, unitNoun_link_some, formula42, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula61, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit]) | link_context | link_split_if | (link_stuck [Cape.toNoun, Regs.toNoun_mk, listNoun, regs_open, getCore_link, tems_list, unitNoun_link_none, unitNoun_link_some, formula42, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula61, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun, Regs.toNoun_mk, listNoun, regs_open, getCore_link, tems_list, unitNoun_link_none, unitNoun_link_some, formula42, getJaO_link, getJu_link, getJuT_link, getJu_list, getJuT_set, formula61, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
