import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_6_0_0

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^6/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SwitchChains
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/switch-chains/$/^6/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_cases_loop_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/switch-chains/$/^6/$/^0/$».row.k

theorem switch_chains_cases_loop_formula : store.env «s5/switch-chains/$/^6/$/^0/$».row.f = formula19 := bell19_formula

theorem switch_chains_cases_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^6/$/^0/$».row.k x) :
    minkR lib gul t x formula19 = nommG lib gul t x «s5/switch-chains/$/^6/$/^0/$».nomm := switch_chains_cases_loop_formula ▸ «s5/switch-chains/$/^6/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `cases-loop` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`saw acc ces` any nouns that are their encodings, where the model `casesLoopC` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^6/$/^0».link (lib : Lib) {ctx : Noun} (ces : List SkaModel.Opt.SCase) (saw : S) (acc : List SkaModel.Opt.SCase) (hl2 : slot? 67108863 ctx = some Pill.layer2) (hl1 : slot? 134217727 ctx = some Pill.layer1) :
    ∀ (x_saw x_acc x_ces : Noun),
      fits store switch_chains_cases_loop_context ctx →
      x_saw = (HoonSet.toNoun saw) → x_acc = (listNoun swCaseN acc) → x_ces = (listNoun swCaseN ces) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula19 (C (C x_saw x_acc) (C formula20 (C x_ces ctx)))) formula19
        = some (Tone.zero (listNoun swCaseN (casesLoopC ces saw acc))) := by
  link_no_info (
  fun_induction casesLoopC ces saw acc <;> intro x_saw x_acc x_ces hctx hx_saw hx_acc hx_ces gul tr <;> subst hx_saw hx_acc hx_ces
  all_goals (try rw [switch_chains_cases_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^6/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swCaseN, formula33, hasIn_link, hasInT_link, formula34, putIn_link, putInT_link, formula51, sortGth_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^6/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swCaseN, formula33, hasIn_link, hasInT_link, formula34, putIn_link, putInT_link, formula51, sortGth_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, swCaseN, genNoun_fold, blob_fold]; done))) | (link_rw (sort_link lib (pn := swCaseN) (p := fun a b => decide (a.c < b.c))) (first | rfl | (intro x hx y hy gul tr; exact «s5/switch-chains/$/^6/$/^0/$/^0».link lib x y (by first | assumption | (simp [nock_exec, *]; done)) _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) rfl rfl gul tr) | (simp [listNoun]; done))) | (link_peek <;> (try link_norm [listNoun, swCaseN, formula33, hasIn_link, hasInT_link, formula34, putIn_link, putInT_link, formula51, sortGth_link, slotLit]) <;> try link_simp [«s5/switch-chains/$/^6/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, listNoun, swCaseN, formula33, hasIn_link, hasInT_link, formula34, putIn_link, putInT_link, formula51, sortGth_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, swCaseN, formula33, hasIn_link, hasInT_link, formula34, putIn_link, putInT_link, formula51, sortGth_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, swCaseN, formula33, hasIn_link, hasInT_link, formula34, putIn_link, putInT_link, formula51, sortGth_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization
