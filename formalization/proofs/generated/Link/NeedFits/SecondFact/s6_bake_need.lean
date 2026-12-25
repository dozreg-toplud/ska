import proofs.generated.Link.NeedFits.SecondFact.Common
import proofs.generated.Link.NeedFits.SecondFact.s6_bake_need_0

/-
Table `NeedFits`, arm `s6/bake-need/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/bake-need/$` knows of the context of its gate. -/
noncomputable abbrev bake_need_context : Knowledge := Knowledge.slotP store [true, true] «s6/bake-need/$».row.k

theorem bake_need_formula : store.env «s6/bake-need/$».row.f = formula5 := bell5_formula

theorem bake_need_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/bake-need/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s6/bake-need/$».nomm := bake_need_formula ▸ «s6/bake-need/$».runs_nomm lib gul t hx

/-- **The second fact of `+bake-need`** (generated): on the gate with the sample `[ned know]`, the Nock of the pill is `bakeGo`. -/
theorem «s6/bake-need».link (lib : Lib) {ctx : Noun} (hctx : fits store bake_need_context ctx) (ned : Need) (know : Sock) :
    ∀ r, bakeGo ned know [] = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C (needNoun ned) know.toNoun) ctx)) formula5 = some (Tone.zero (C (needNoun r.1) (listNoun (fun x => (C (A x.1) x.2)) r.2))) := by
  link_no_info (
  intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [bake_need_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/bake-need/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/bake-need/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun] | (link_rw («s6/bake-need/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun]) <;> try link_simp [«s6/bake-need/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun]) | link_context | (link_hyp_split <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun]))
  all_goals (try grind)
  )

end Gen.NeedFits
end Link
end Formalization
