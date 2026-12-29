import proofs.generated.Link.WorkerRead.SecondFact.Common

/-
Table `WorkerRead`, arm `s6/lax-out/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WorkerRead
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/lax-out/$` knows of the context of its gate. -/
noncomputable abbrev lax_out_context : Knowledge := Knowledge.slotP store [true, true] «s6/lax-out/$».row.k

theorem lax_out_formula : store.env «s6/lax-out/$».row.f = formula7 := bell7_formula

theorem lax_out_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lax-out/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s6/lax-out/$».nomm := lax_out_formula ▸ «s6/lax-out/$».runs_nomm lib gul t hx

/-- **The second fact of `+lax-out`** (generated): on the gate with the sample `[ned w]`, the Nock of the pill is `laxOut`. -/
theorem «s6/lax-out».link (lib : Lib) {ctx : Noun} (hctx : fits store lax_out_context ctx) (ned : NeedOrd) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C ned.toNoun (A 1)) ctx)) formula7
      = some (Tone.zero (laxOut false ned).toNoun) := by
  link_no_info (
  fun_induction laxOut false ned <;> intros
  all_goals (try simp only [link_flag_true, link_flag_false] at *)
  all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth, flag])
  all_goals (try rw [lax_out_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/lax-out/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth, flag])
  link_rounds 40 (any_goals (first | link_simp [«s6/lax-out/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth, flag] | (simp only [link_flag_true, link_flag_false] at *) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth, flag]) <;> try link_simp [«s6/lax-out/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth, flag]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth, flag])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, consOrd, uniBoth, flag]))
  all_goals (try grind)
  )

end Gen.WorkerRead
end Link
end Formalization
