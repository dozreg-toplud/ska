import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/alias/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev alias_del_context : Knowledge := Knowledge.slotP store [true, true, true] «s5/alias/$/^0/$/^0/$».row.k

theorem alias_del_formula : store.env «s5/alias/$/^0/$/^0/$».row.f = formula10 := bell10_formula

theorem alias_del_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula10 = nommG lib gul t x «s5/alias/$/^0/$/^0/$».nomm := alias_del_formula ▸ «s5/alias/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `del` of `+alias`** (generated), in the call form: on its subject with the variables
`j acc` any nouns that are their encodings, where the model `delJuB` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/$/^0».link (lib : Lib) {ctx spre : Noun} (j : Jmp) (acc : FinMap Nat (FinMap Nat Unit)) (o : Nat) (hl2 : slot? 2097151 ctx = some Pill.layer2) (ho : slot? 494 ctx = some (A o)) :
    ∀ (x_j x_acc : Noun),
      fits store alias_del_context ctx →
      x_j = j.toNoun → x_acc = (jugN acc) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C (C x_j x_acc) (C spre ctx))) formula10
        = some (Tone.zero (jugN (delJuB acc j.there o))) := by
  link_no_info (
  intro x_j x_acc hctx hx_j hx_acc gul tr; subst hx_j hx_acc; unfold delJuB
  all_goals (try rw [alias_del_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, Jmp.toNoun_mk, delJuA_link, delJuB, formula28, delJuT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, Jmp.toNoun_mk, delJuA_link, delJuB, formula28, delJuT_link, slotLit] | (rw [row23_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Jmp.toNoun_mk, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Jmp.toNoun_mk, delJuA_link, delJuB, formula28, delJuT_link, slotLit]) <;> try link_simp [«s5/alias/$/^0/$/^0/$».nomm, «row23/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula55_fold, formula20_fold, formula23_fold, formula21_fold, formula33_fold, formula7_fold_nested, formula9_fold_nested, Jmp.toNoun_mk, delJuA_link, delJuB, formula28, delJuT_link, slotLit]) | link_context | link_split_if | (link_stuck [Jmp.toNoun_mk, delJuA_link, delJuB, formula28, delJuT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, delJuA_link, delJuB, formula28, delJuT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization
