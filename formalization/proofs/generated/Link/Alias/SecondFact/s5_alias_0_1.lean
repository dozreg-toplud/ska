import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/alias/$/^0/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev alias_entry_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/alias/$/^0/$/^1/$».row.k

theorem alias_entry_formula : store.env «s5/alias/$/^0/$/^1/$».row.f = formula11 := bell11_formula

theorem alias_entry_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/$/^1/$».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «s5/alias/$/^0/$/^1/$».nomm := alias_entry_formula ▸ «s5/alias/$/^0/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `entry` of `+alias`** (generated), in the call form: on its subject with the variables
`r info` any nouns that are their encodings, where the model `entryLoopT` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/$/^1».link (lib : Lib) {ctx spre : Noun} (nargs n r : Nat) (info : TreapMap Hoon.mugF (InfoRegT FinMap)) (sgen : Noun) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hn : slot? 60 ctx = some (A nargs)) (hgen : slot? 6 ctx = some sgen) :
    ∀ (rs : TreapMap Hoon.mugF (InfoRegT FinMap)) (x_r x_info : Noun),
      fits store alias_entry_context ctx → entryLoopT nargs n r info = some rs →
      x_r = (A r) → x_info = (HoonMap.toNoun InfoRegT.toNoun info) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula11 (C x_r (C x_info (C spre ctx)))) formula11
        = some (Tone.zero (C (HoonMap.toNoun InfoRegT.toNoun rs) sgen)) := by
  link_no_info (
  fun_induction entryLoopT nargs n r info <;> intro rs x_r x_info hctx he hx_r hx_info gul tr <;> subst hx_r hx_info
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [alias_entry_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/$/^1/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, infoReg_bunt_noun, formula30, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/$/^1/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, infoReg_bunt_noun, formula30, putBy_link, putByT_link, slotLit] | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [infoReg_bunt_noun, formula30, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s5/alias/$/^0/$/^1/$».nomm, «row22/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula22_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, infoReg_bunt_noun, formula30, putBy_link, putByT_link, slotLit]) | link_context | link_split_if | (link_stuck [infoReg_bunt_noun, formula30, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [infoReg_bunt_noun, formula30, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
