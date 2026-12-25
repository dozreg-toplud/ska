import proofs.generated.Link.Alias.SecondFact.Common
import proofs.generated.Link.Alias.SecondFact.s5_alias_0_param_info
import proofs.generated.Link.Alias.SecondFact.s5_alias_0_11_0

/-
Table `Alias`, arm `s5/alias/$/^0/$/^11/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/alias/$/^0/$/^11/$` knows of the context of its gate. -/
noncomputable abbrev alias_pars_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true] «s5/alias/$/^0/$/^11/$».row.k

theorem alias_pars_formula : store.env «s5/alias/$/^0/$/^11/$».row.f = formula16 := bell16_formula

theorem alias_pars_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/$/^11/$».row.k x) :
    minkR lib gul t x formula16 = nommG lib gul t x «s5/alias/$/^0/$/^11/$».nomm := alias_pars_formula ▸ «s5/alias/$/^0/$/^11/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `pars` of `+alias`** (generated), in the call form: on its subject with the variables
`out edges par info loc` any nouns that are their encodings, where the model `aliasParsL` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/$/^11».link (lib : Lib) {ctx sbt simms sinfo spre scb snew sold simmsg sgt : Noun} (info : InfoMaps) (out : List Nat) (par : List Nat) (edges : List (Nat × List (Option Nat))) (loc : TreapMap Hoon.mugF (InfoRegT FinMap)) (hl2 : slot? 524287 ctx = some Pill.layer2) (hk_scb : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, false] «s5/alias/$/^0/$/^11/$».row.k) scb) :
    ∀ (rs : List Nat × TreapMap Hoon.mugF (InfoRegT FinMap)) (x_out x_edges x_par x_info x_loc : Noun),
      fits store alias_pars_context ctx → aliasParsL info out par edges loc = some rs →
      x_out = (listNoun A out) → x_edges = (listNoun (fun x => (C (A x.1) (listNoun (unitNoun A) x.2))) edges) → x_par = (listNoun A par) → x_info = (infoMapsN info) → x_loc = (HoonMap.toNoun InfoRegT.toNoun loc) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula16 (C x_out (C x_edges (C (C x_par sbt) (C simms (C sinfo (C spre (C scb (C (C snew (C sold (C x_info (C simmsg (C x_loc sgt))))) ctx))))))))) formula16
        = some (Tone.zero (C (listNoun A rs.1) (C snew (C sold (C (infoMapsN info) (C simmsg (C (HoonMap.toNoun InfoRegT.toNoun rs.2) sgt))))))) := by
  link_no_info (
  fun_induction aliasParsL info out par edges loc <;> intro rs x_out x_edges x_par x_info x_loc hctx he hx_out hx_edges hx_par hx_info hx_loc gul tr <;> subst hx_out hx_edges hx_par hx_info hx_loc
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    (try (
      have h_param_info : ∀ (ins : List (Option (InfoRegT FinMap))) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (listNoun (unitNoun (fun x => x.toNoun)) ins) ctx)) formula5
              = some (Tone.zero (paramInfoT ins).toNoun) :=
          fun ins gul tr => «s5/alias/$/^0/param-info».link lib (ctx := ctx) (by prove_fits!) ins (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [paramInfoT, formula37, infoReg_bunt_noun, setNoun_empty_fin, lentCons_link] at h_param_info)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [alias_pars_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/$/^11/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, edgeTailT, listNoun_nil_link, formula29, putBy_link, putByT_link, formula44, flop_link, formula45, formula46, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/$/^11/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, edgeTailT, listNoun_nil_link, formula29, putBy_link, putByT_link, formula44, flop_link, formula45, formula46, slotLit] | (rw [row23_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw («s5/alias/$/^0/param-info».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, InfoRegT.toNoun_mk, InfoRegT.toNoun_wut, InfoRegT.toNoun_ne_atom, InfoRegT.atom_ne_toNoun, unitNoun_A_eq, unitNoun_n_eq, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, genNoun_fold, blob_fold]; done))) | (link_rw (turnM_link lib (fun e : Nat × List (Option Nat) => C (A e.1) (listNoun (unitNoun A) e.2)) (unitNoun (fun x : InfoRegT FinMap => x.toNoun)) (fun e => aliasInL info e.1 e.2)) (first | assumption | rfl | (simp [listNoun]; done) | (intro e _ y hy gul tr; exact «s5/alias/$/^0/$/^11/$/^0».link lib info e.1 e.2 (by simp [slotLit, *]) (by simp [slotLit]) y _ _ (by first | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) hy rfl rfl gul tr))) | (link_rw (turnM_link lib (fun e : Nat × List (Option Nat) => C (A e.1) (listNoun (unitNoun A) e.2)) (fun e : Nat × List (Option Nat) => C (A e.1) (listNoun (unitNoun A) e.2)) edgeTailT) (first | assumption | rfl | (simp [listNoun]; done) | (intro e _ y hy gul tr; obtain ⟨ep, ea⟩ := e; cases ea <;> simp [edgeTailT] at hy; subst hy; link_simp [slotLit, listNoun]; done))) | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, edgeTailT, listNoun_nil_link, formula29, putBy_link, putByT_link, formula44, flop_link, formula45, formula46, slotLit]) <;> try link_simp [«s5/alias/$/^0/$/^11/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, edgeTailT, listNoun_nil_link, formula29, putBy_link, putByT_link, formula44, flop_link, formula45, formula46, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, edgeTailT, listNoun_nil_link, formula29, putBy_link, putByT_link, formula44, flop_link, formula45, formula46, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, edgeTailT, listNoun_nil_link, formula29, putBy_link, putByT_link, formula44, flop_link, formula45, formula46, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
