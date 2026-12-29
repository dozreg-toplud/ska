import proofs.generated.Link.NaryShape.SecondFact.Common

/-
Table `NaryShape`, arm `s6/lay-fits/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/lay-fits/$` knows of the context of its gate. -/
noncomputable abbrev lay_fits_context : Knowledge := Knowledge.slotP store [true, true] «s6/lay-fits/$».row.k

theorem lay_fits_formula : store.env «s6/lay-fits/$».row.f = formula8 := bell8_formula

theorem lay_fits_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-fits/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s6/lay-fits/$».nomm := lay_fits_formula ▸ «s6/lay-fits/$».runs_nomm lib gul t hx

/-- **The second fact of `+lay-fits`** (generated): on the gate with the sample `[v n]`, the Nock of the pill is `layFits`. -/
theorem «s6/lay-fits».link (lib : Lib) {ctx : Noun} (hctx : fits store lay_fits_context ctx) (v : Lay) (n : NeedOrd) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C (C (layNoun v) n.toNoun) ctx)) formula8
      = some (Tone.zero (flag (layFits v n))) := by
  link_no_info (
  fun_induction layFits v n <;> intros
  all_goals (try link_norm [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])
  all_goals (try rw [lay_fits_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/lay-fits/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula10_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula13_fold, layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])
  link_rounds 40 (any_goals (first | link_simp [«s6/lay-fits/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula10_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula13_fold, layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag] | (link_peek <;> (try link_norm [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) <;> try link_simp [«s6/lay-fits/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula10_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula13_fold, layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) | link_context | link_split_if | (link_stuck [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]))
  all_goals (try grind)
  )

end Gen.NaryShape
end Link
end Formalization
