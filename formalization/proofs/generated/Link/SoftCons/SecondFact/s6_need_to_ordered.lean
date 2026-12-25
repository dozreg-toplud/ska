import proofs.generated.Link.SoftCons.SecondFact.Common

/-
Table `SoftCons`, arm `s6/need-to-ordered/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftCons
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/need-to-ordered/$` knows of the context of its gate. -/
noncomputable abbrev need_to_ordered_context : Knowledge := Knowledge.slotP store [true, true] «s6/need-to-ordered/$».row.k

theorem need_to_ordered_formula : store.env «s6/need-to-ordered/$».row.f = formula0 := bell0_formula

theorem need_to_ordered_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/need-to-ordered/$».nomm := need_to_ordered_formula ▸ «s6/need-to-ordered/$».runs_nomm lib gul t hx

/-- **The second fact of `+need-to-ordered`** (generated): on the gate with the sample `[ned]`, the Nock of the pill is `needToOrd`. -/
theorem «s6/need-to-ordered».link (lib : Lib) {ctx : Noun} (hctx : fits store need_to_ordered_context ctx) (ned : Need) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (needNoun ned) ctx)) formula0
      = some (Tone.zero (needToOrd ned).toNoun) := by
  link_no_info (
  fun_induction needToOrd ned <;> intros
  all_goals (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, NeedOrd.toNoun])
  all_goals (try rw [need_to_ordered_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/need-to-ordered/$».nomm, «row10/».nomm, formula0_fold, formula10_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula7_fold, formula0_fold_nested, formula7_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, NeedOrd.toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/need-to-ordered/$».nomm, «row10/».nomm, formula0_fold, formula10_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula7_fold, formula0_fold_nested, formula7_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, NeedOrd.toNoun] | (rw [row10_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, NeedOrd.toNoun]) <;> try link_simp [«s6/need-to-ordered/$».nomm, «row10/».nomm, formula0_fold, formula10_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula7_fold, formula0_fold_nested, formula7_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, NeedOrd.toNoun]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, NeedOrd.toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, NeedOrd.toNoun]))
  all_goals (try grind)
  )

end Gen.SoftCons
end Link
end Formalization
