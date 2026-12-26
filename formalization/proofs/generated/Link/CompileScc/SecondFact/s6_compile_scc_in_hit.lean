import proofs.generated.Link.CompileScc.SecondFact.Common
import proofs.generated.Link.CompileScc.SecondFact.s6_compile_scc_in_0

/-
Table `CompileScc`, arm `s6/compile-scc-in/$@hit`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CompileScc
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/compile-scc-in/$@hit` knows of the context of its gate. -/
noncomputable abbrev compile_scc_in_hit_context : Knowledge := Knowledge.slotP store [true, true] «s6/compile-scc-in/$».row.k

theorem compile_scc_in_hit_formula : store.env «s6/compile-scc-in/$».row.f = formula3 := bell3_formula

theorem compile_scc_in_hit_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-scc-in/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s6/compile-scc-in/$».nomm := compile_scc_in_hit_formula ▸ «s6/compile-scc-in/$».runs_nomm lib gul t hx

/-- **The second fact of `+compile-scc-in@hit`** (generated): on the gate with the sample `[scc long_ska jets_hot cache]`, the Nock of the pill is `sccInHitX`. -/
theorem «s6/compile-scc-in@hit».link (lib : Lib) {ctx : Noun} (hctx : fits store compile_scc_in_hit_context ctx) (sc : FinMap Bell Unit) (lsN jhN crest : Noun) (nary : FinMap Bell (Straight Raw.RawStGenCheck.TM)) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ r, sccInHitX sc nary = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C (FinMap.setNoun sc) (C lsN (C jhN (C (FinMap.toNoun Straight.toNoun nary) crest)))) ctx)) formula3 = some (Tone.zero (C (FinMap.toNoun Straight.toNoun r) (C (FinMap.toNoun Straight.toNoun nary) crest))) := by
  link_no_info (
  unfold sccInHitX; intro r he gul tr; intros
  all_goals (try rw [compile_scc_in_hit_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/compile-scc-in/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula12_fold, formula14_fold, formula16_fold, formula20_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, cacheNoun_mk, cacheNoun_wut, gasPairs_link, tapInB_link, formula10, hasJuT_link, formula11, formula13, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula17, formula18, formula19, gasBy_link, gasByT_link, formula21, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/compile-scc-in/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula12_fold, formula14_fold, formula16_fold, formula20_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, cacheNoun_mk, cacheNoun_wut, gasPairs_link, tapInB_link, formula10, hasJuT_link, formula11, formula13, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula17, formula18, formula19, gasBy_link, gasByT_link, formula21, slotLit] | (link_rw (turnM_link lib (pn := fun (p : Bell) => p.toNoun) (pb := fun (y : Bell × Straight Raw.RawStGenCheck.TM) => (C (y).1.toNoun (Straight.toNoun (y).2))) (g := fun (p : Bell) => sccPairX nary p)) (first | assumption | rfl | (intro p hp y hy gul tr; exact «s6/compile-scc-in/$/^0».link lib (p) (nary) hl2 y _ _ (by first | prove_fits! | prove_fits_door!) hy rfl rfl gul tr) | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun]; done))) | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (turn_link lib) (first | (intro x hx; first | exact h_turn x _ _ | exact h_turn x hx _ _ | exact rfl | simp only [nock_exec]; exact rfl) | assumption | (simp [nock_exec, *]; done))) | (link_rw (levy_link lib) (first | first | rfl | assumption | intro x _ gul tr; first | exact h_gate x _ _ gul tr | exact h_gate x _ gul tr | assumption | (simp [nock_exec, *]; done))) | (link_rw (levy_link lib (pn := fun (p : Bell) => p.toNoun) (p := fun (p : Bell) => Ana.Treap.has nary p)) (first | assumption | rfl | (intro p hp gul tr; exact hasByT_link lib Straight.toNoun nary p gul tr) | (simp [listNoun]; done))) | (simp only [ite_eq_left (by assumption : ∀ x : Bell, x ∈ Total.tapKeys sc → Ana.Treap.has nary x = true)]) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, cacheNoun_mk, cacheNoun_wut, gasPairs_link, tapInB_link, formula10, hasJuT_link, formula11, formula13, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula17, formula18, formula19, gasBy_link, gasByT_link, formula21, slotLit]) <;> try link_simp [«s6/compile-scc-in/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula12_fold, formula14_fold, formula16_fold, formula20_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, cacheNoun_mk, cacheNoun_wut, gasPairs_link, tapInB_link, formula10, hasJuT_link, formula11, formula13, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula17, formula18, formula19, gasBy_link, gasByT_link, formula21, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, cacheNoun_mk, cacheNoun_wut, gasPairs_link, tapInB_link, formula10, hasJuT_link, formula11, formula13, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula17, formula18, formula19, gasBy_link, gasByT_link, formula21, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, cacheNoun_mk, cacheNoun_wut, gasPairs_link, tapInB_link, formula10, hasJuT_link, formula11, formula13, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula17, formula18, formula19, gasBy_link, gasByT_link, formula21, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [cacheNoun_mk, cacheNoun_wut, gasPairs_link, tapInB_link, formula10, hasJuT_link, formula11, formula13, tapBy_link, tapIn_link, looks_tap, tapBy_link, tapIn_link, looks_tap, ls_tapIn_link, ls_looks_tap, tapInT_link, formula17, formula18, formula19, gasBy_link, gasByT_link, formula21, slotLit]))
  all_goals (try grind)
  )

end Gen.CompileScc
end Link
end Formalization
