import proofs.generated.Link.NeedFits.SecondFact.Common
import proofs.generated.Link.NeedFits.SecondFact.s6_need_fits

/-
Table `NeedFits`, arm `s6/need-fits/$@need-ordered`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.NeedFits
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/need-fits/$@need-ordered` knows of the context of its gate. -/
noncomputable abbrev need_fits_need_ordered_context : Knowledge := Knowledge.slotP store [true, true] «s6/need-fits/$».row.k

theorem need_fits_need_ordered_formula : store.env «s6/need-fits/$».row.f = formula0 := bell0_formula

theorem need_fits_need_ordered_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-fits/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/need-fits/$».nomm := need_fits_need_ordered_formula ▸ «s6/need-fits/$».runs_nomm lib gul t hx

/-- **The second fact of `+need-fits@need-ordered`** (generated): on the gate with the sample `[ned som]`, the Nock of the pill is `ordFits`. -/
theorem «s6/need-fits@need-ordered».link (lib : Lib) {ctx : Noun} (hctx : fits store need_fits_need_ordered_context ctx) (ned : NeedOrd) (som : Noun) :
    ∀ r, ordFits ned som = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C ned.toNoun som) ctx)) formula0 = some (Tone.zero (flag r)) := by
  link_no_info (
  have hlax : ∀ (a : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C (store.env «s6/need-fits/$».row.f) (C (C (A 7889260) (Noun.atom a)) ctx)) (store.env «s6/need-fits/$».row.f) = some (Tone.zero (A 1)) := by
    intro a gul tr; rw [need_fits_formula, need_fits_runs_nomm lib _ _ (by prove_fits)]; link_simp [«s6/need-fits/$».nomm]
  simp only [need_fits_formula] at hlax
  fun_induction ordFits ned som <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [need_fits_need_ordered_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/need-fits/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])
  link_rounds 40 (any_goals (first | link_simp [«s6/need-fits/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag] | (link_rw («s6/need-fits».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) <;> try link_simp [«s6/need-fits/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) | link_context | (link_hyp_split <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]))
  all_goals (try grind)
  )

end Gen.NeedFits
end Link
end Formalization
