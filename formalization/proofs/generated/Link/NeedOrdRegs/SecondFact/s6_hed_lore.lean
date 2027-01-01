import proofs.generated.Link.NeedOrdRegs.SecondFact.Common

/-
Table `NeedOrdRegs`, arm `s6/hed-lore/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.NeedOrdRegs
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/hed-lore/$` knows of the context of its gate. -/
noncomputable abbrev hed_lore_context : Knowledge := Knowledge.slotP store [true, true] «s6/hed-lore/$».row.k

theorem hed_lore_formula : store.env «s6/hed-lore/$».row.f = formula0 := bell0_formula

theorem hed_lore_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hed-lore/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/hed-lore/$».nomm := hed_lore_formula ▸ «s6/hed-lore/$».runs_nomm lib gul t hx

/-- **The second fact of `+hed-lore`** (generated): on the gate with the sample `[l]`, the Nock of the pill is `Lore.hed`. -/
theorem «s6/hed-lore».link (lib : Lib) {ctx : Noun} (hctx : fits store hed_lore_context ctx) (l : Lore) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C l.toNoun ctx)) formula0
      = some (Tone.zero (Lore.hed l).toNoun) := by
  link_no_info (
  unfold Lore.hed; intros
  all_goals (try link_norm [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit])
  all_goals (try rw [hed_lore_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/hed-lore/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula4_fold_nested, Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/hed-lore/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula4_fold_nested, Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit] | (rw [row6_runs_nomm lib _ _ (by prove_fits)]) | (rw [row7_runs_nomm lib _ _ (by prove_fits)]) | (rw [row8_runs_nomm lib _ _ (by prove_fits)]) | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row10_runs_nomm lib _ _ (by prove_fits)]) | (rw [row11_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit]) <;> try link_simp [«s6/hed-lore/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula4_fold_nested, Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit]) | link_context | link_split_if | (link_stuck [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Lore.toNoun, Cape.toNoun, Lore.hed, caHed_capeHed, capeHed, slotLit]))
  all_goals (try grind)
  )

end Gen.NeedOrdRegs
end Link
end Formalization
