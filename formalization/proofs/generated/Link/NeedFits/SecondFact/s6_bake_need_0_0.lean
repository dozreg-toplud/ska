import proofs.generated.Link.NeedFits.SecondFact.Common

/-
Table `NeedFits`, arm `s6/bake-need/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/bake-need/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev bake_need_all_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true] «s6/bake-need/$/^0/$/^0/$».row.k

theorem bake_need_all_formula : store.env «s6/bake-need/$/^0/$/^0/$».row.f = formula3 := bell3_formula

theorem bake_need_all_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/bake-need/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s6/bake-need/$/^0/$/^0/$».nomm := bake_need_all_formula ▸ «s6/bake-need/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `all` of `+bake-need`** (generated), in the call form: on its subject with the variables
`ned j imm` any nouns that are their encodings, where the model `bakeAll` returns, the Nock of the pill returns its value. -/
theorem «s6/bake-need/$/^0/$/^0».link (lib : Lib) {ctx kk kw : Noun} (ned : Need) (j : Sock) (imm : List (Nat × Noun)) :
    ∀ (rs : List (Nat × Noun)) (x_ned x_j x_imm : Noun),
      fits store bake_need_all_context ctx → bakeAll ned j imm = some rs →
      x_ned = (needNoun ned) → x_j = j.toNoun → x_imm = (listNoun (fun x => (C (A x.1) x.2)) imm) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C x_j (C formula4 (C kk (C x_imm (C formula5 (C (C x_ned kw) ctx))))))) formula3
        = some (Tone.zero (listNoun (fun x => (C (A x.1) x.2)) rs)) := by
  link_no_info (
  fun_induction bakeAll ned j imm <;> intro rs x_ned x_j x_imm hctx he hx_ned hx_j hx_imm gul tr <;> subst hx_ned hx_j hx_imm
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [bake_need_all_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/bake-need/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, knownData, So.hed, So.tel])
  link_rounds 40 (any_goals (first | link_simp [«s6/bake-need/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, knownData, So.hed, So.tel] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, knownData, So.hed, So.tel]) <;> try link_simp [«s6/bake-need/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, knownData, So.hed, So.tel]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, knownData, So.hed, So.tel])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, knownData, So.hed, So.tel]))
  all_goals (try grind)
  )

end Gen.NeedFits
end Link
end Formalization
