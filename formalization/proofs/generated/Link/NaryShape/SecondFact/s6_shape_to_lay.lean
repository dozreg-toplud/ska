import proofs.generated.Link.NaryShape.SecondFact.Common

/-
Table `NaryShape`, arm `s6/shape-to-lay/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.NaryShape
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/shape-to-lay/$` knows of the context of its gate. -/
noncomputable abbrev shape_to_lay_context : Knowledge := Knowledge.slotP store [true, true] «s6/shape-to-lay/$».row.k

theorem shape_to_lay_formula : store.env «s6/shape-to-lay/$».row.f = formula13 := bell13_formula

theorem shape_to_lay_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/shape-to-lay/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s6/shape-to-lay/$».nomm := shape_to_lay_formula ▸ «s6/shape-to-lay/$».runs_nomm lib gul t hx

/-- **The second fact of `+shape-to-lay`** (generated): on the gate with the sample `[n]`, the Nock of the pill is `shapeToLay`. -/
theorem «s6/shape-to-lay».link (lib : Lib) {ctx : Noun} (hctx : fits store shape_to_lay_context ctx) (n : NeedOrd) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C n.toNoun ctx)) formula13
      = some (Tone.zero (layNoun (shapeToLay n))) := by
  link_no_info (
  fun_induction shapeToLay n <;> intros
  all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, layNoun])
  all_goals (try rw [shape_to_lay_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/shape-to-lay/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula27_fold, formula13_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, layNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/shape-to-lay/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula27_fold, formula13_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, layNoun] | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, layNoun]) <;> try link_simp [«s6/shape-to-lay/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula27_fold, formula13_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, layNoun]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, layNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, layNoun]))
  all_goals (try grind)
  )

end Gen.NaryShape
end Link
end Formalization
