import proofs.generated.Link.Optimize.SecondFact.Common

/-
Table `Optimize`, arm `s5/optimize-ssa/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Optimize
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/optimize-ssa/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev optimize_ssa_loop_context : Knowledge := Knowledge.slotP store [true, true, true] «s5/optimize-ssa/$/^0/$».row.k

theorem optimize_ssa_loop_formula : store.env «s5/optimize-ssa/$/^0/$».row.f = formula0 := bell0_formula

theorem optimize_ssa_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize-ssa/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s5/optimize-ssa/$/^0/$».nomm := optimize_ssa_loop_formula ▸ «s5/optimize-ssa/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `loop` of `+optimize-ssa`** (generated), in the call form: on its subject with the variables
`s` any nouns that are their encodings, where the model `optLoopG` returns, the Nock of the pill returns its value. -/
theorem «s5/optimize-ssa/$/^0».link (lib : Lib) {ctx : Noun} (onc : Straight (TreapMap Hoon.mugF) → Option (Bool × Straight (TreapMap Hoon.mugF))) (n : Nat) (s : Straight (TreapMap Hoon.mugF)) (h_onc : ∀ (s : Straight (TreapMap Hoon.mugF)) (r : Bool × Straight (TreapMap Hoon.mugF)), onc s = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C s.toNoun ctx)) formula3 = some (Tone.zero (C (flag r.1) r.2.toNoun))) :
    ∀ (rs : Straight (TreapMap Hoon.mugF)) (x_s : Noun),
      fits store optimize_ssa_loop_context ctx → optLoopG onc n s = some rs →
      x_s = s.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C formula1 (C x_s ctx))) formula0
        = some (Tone.zero rs.toNoun) := by
  link_no_info (
  fun_induction optLoopG onc n s <;> intro rs x_s hctx he hx_s gul tr <;> subst hx_s
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [optimize_ssa_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/optimize-ssa/$/^0/$».nomm, formula0_fold, formula3_fold, formula1_fold, formula2_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])
  link_rounds 40 (any_goals (first | link_simp [«s5/optimize-ssa/$/^0/$».nomm, formula0_fold, formula3_fold, formula1_fold, formula2_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (link_rw (h_onc) (first | assumption)) | (link_peek <;> (try link_norm [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) <;> try link_simp [«s5/optimize-ssa/$/^0/$».nomm, formula0_fold, formula3_fold, formula1_fold, formula2_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) | link_context | link_split_if | (link_stuck [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]))
  all_goals (try grind)
  )

end Gen.Optimize
end Link
end Formalization
