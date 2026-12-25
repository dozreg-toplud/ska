import proofs.generated.Link.MeetSure.SecondFact.Common

/-
Table `MeetSure`, arm `s6/meet-sure/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.MeetSure
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/meet-sure/$` knows of the context of its gate. -/
noncomputable abbrev meet_sure_context : Knowledge := Knowledge.slotP store [true, true] «s6/meet-sure/$».row.k

theorem meet_sure_formula : store.env «s6/meet-sure/$».row.f = formula0 := bell0_formula

theorem meet_sure_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/meet-sure/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/meet-sure/$».nomm := meet_sure_formula ▸ «s6/meet-sure/$».runs_nomm lib gul t hx

/-- **The second fact of `+meet-sure`** (generated): on the gate with the sample `[a b]`, the Nock of the pill is `meetSure`. -/
theorem «s6/meet-sure».link (lib : Lib) {ctx : Noun} (hctx : fits store meet_sure_context ctx) (a : NeedOrd) (b : NeedOrd) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C a.toNoun b.toNoun) ctx)) formula0
      = some (Tone.zero (meetSure a b).toNoun) := by
  link_no_info (
  fun_induction meetSure a b <;> intros
  all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd])
  all_goals (try rw [meet_sure_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/meet-sure/$».nomm, formula0_fold, formula1_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd])
  link_rounds 40 (any_goals (first | link_simp [«s6/meet-sure/$».nomm, formula0_fold, formula1_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd] | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd]) <;> try link_simp [«s6/meet-sure/$».nomm, formula0_fold, formula1_fold, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd]))
  all_goals (try grind)
  )

end Gen.MeetSure
end Link
end Formalization
