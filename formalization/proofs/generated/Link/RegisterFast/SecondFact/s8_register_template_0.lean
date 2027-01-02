import proofs.generated.Link.RegisterFast.SecondFact.Common

/-
Table `RegisterFast`, arm `s8/register-template/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RegisterFast
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/register-template/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev register_template_trap_context : Knowledge := Knowledge.slotP store [true, true] «s8/register-template/$/^0/$».row.k

theorem register_template_trap_formula : store.env «s8/register-template/$/^0/$».row.f = formula2 := bell2_formula

theorem register_template_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-template/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s8/register-template/$/^0/$».nomm := register_template_trap_formula ▸ «s8/register-template/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+register-template`** (generated), in the call form: on its subject with the variables
`s` any nouns that are their encodings, where the model `normTrap` returns, the Nock of the pill returns its value. -/
theorem «s8/register-template/$/^0».link (lib : Lib) {ctx : Noun} (s : Sock) :
    ∀ (rs : Sock) (x_s : Noun),
      fits store register_template_trap_context ctx → normTrap s = some rs →
      x_s = s.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C x_s ctx)) formula2
        = some (Tone.zero rs.toNoun) := by
  link_no_info (
  fun_induction normTrap s <;> intro rs x_s hctx he hx_s gul tr <;> subst hx_s
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [register_template_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/register-template/$/^0/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Cape.toNoun_eq_atom, Cape.atom_eq_toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s8/register-template/$/^0/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Cape.toNoun_eq_atom, Cape.atom_eq_toNoun] | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Cape.toNoun_eq_atom, Cape.atom_eq_toNoun]) <;> try link_simp [«s8/register-template/$/^0/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Cape.toNoun_eq_atom, Cape.atom_eq_toNoun]) | link_context | link_split_if | (link_stuck [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Cape.toNoun_eq_atom, Cape.atom_eq_toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Cape.toNoun_eq_atom, Cape.atom_eq_toNoun]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
