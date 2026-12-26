import proofs.generated.Link.NeedFits.SecondFact.Common
import proofs.generated.Link.NeedFits.SecondFact.s6_need_fits
import proofs.generated.Link.NeedFits.SecondFact.s6_need_fits_need_ordered
import proofs.generated.Link.NeedFits.SecondFact.s6_bake_need_0_0

/-
Table `NeedFits`, arm `s6/bake-need/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/bake-need/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev bake_need_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/bake-need/$/^0/$».row.k

theorem bake_need_trap_formula : store.env «s6/bake-need/$/^0/$».row.f = formula4 := bell4_formula

theorem bake_need_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/bake-need/$/^0/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s6/bake-need/$/^0/$».nomm := bake_need_trap_formula ▸ «s6/bake-need/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+bake-need`** (generated), in the call form: on its subject with the variables
`ned know imm k` any nouns that are their encodings, where the model `bakeGo` returns, the Nock of the pill returns its value. -/
theorem «s6/bake-need/$/^0».link (lib : Lib) {ctx : Noun} (ned : Need) (know : Sock) (imm : List (Nat × Noun)) (k : Sock) :
    ∀ (rs : Need × List (Nat × Noun)) (x_ned x_know x_imm x_k : Noun),
      fits store bake_need_trap_context ctx → bakeGo ned k imm = some rs →
      x_ned = (needNoun ned) → x_know = know.toNoun → x_imm = (listNoun (fun x => (C (A x.1) x.2)) imm) → x_k = k.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C x_k (C x_imm (C formula5 (C (C x_ned x_know) ctx))))) formula4
        = some (Tone.zero (C (needNoun rs.1) (listNoun (fun x => (C (A x.1) x.2)) rs.2))) := by
  link_no_info (
  fun_induction bakeGo ned k imm <;> intro rs x_ned x_know x_imm x_k hctx he hx_ned hx_know hx_imm hx_k gul tr <;> subst hx_ned hx_know hx_imm hx_k
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    have hfn : ∀ (som gul : Noun) (tr : Trace), minkR lib gul tr (C (store.env «s6/need-fits/$».row.f) (C (C (C (A 1701736302) (A 0)) som) ctx)) (store.env «s6/need-fits/$».row.f) = some (Tone.zero (A 0)) := fun som gul tr => by
      rw [need_fits_formula]; exact «s6/need-fits».link lib (by prove_fits) Need.none som true (by simp [needFits]) gul tr
    have hft : ∀ (r : Nat) (som gul : Noun) (tr : Trace), minkR lib gul tr (C (store.env «s6/need-fits/$».row.f) (C (C (C (A 1936287860) (A r)) som) ctx)) (store.env «s6/need-fits/$».row.f) = some (Tone.zero (A 0)) := fun r som gul tr => by
      rw [need_fits_formula]; exact «s6/need-fits».link lib (by prove_fits) (Need.this r) som true (by simp [needFits]) gul tr
    have hfp : ∀ (p q : Need) (som : Noun) (r : Bool) (gul : Noun) (tr : Trace), needFits (Need.pair p q) som = some r → minkR lib gul tr (C (store.env «s6/need-fits/$».row.f) (C (C (C (needNoun p) (needNoun q)) som) ctx)) (store.env «s6/need-fits/$».row.f) = some (Tone.zero (flag r)) := fun p q som r gul tr he => by
      rw [need_fits_formula]; exact «s6/need-fits».link lib (by prove_fits) (Need.pair p q) som r he gul tr
    have hfb : ∀ (r0 : Nat) (h t : Need) (som : Noun) (r : Bool) (gul : Noun) (tr : Trace), needFits (Need.both r0 h t) som = some r → minkR lib gul tr (C (store.env «s6/need-fits/$».row.f) (C (C (C (A 1752461154) (C (A r0) (C (needNoun h) (needNoun t)))) som) ctx)) (store.env «s6/need-fits/$».row.f) = some (Tone.zero (flag r)) := fun r0 h t som r gul tr he => by
      rw [need_fits_formula]; exact «s6/need-fits».link lib (by prove_fits) (Need.both r0 h t) som r he gul tr
    simp only [need_fits_formula] at hfn hft hfp hfb)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [bake_need_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/bake-need/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, bakeTest, So.hed, So.tel, consNeed, formula6, caAll_link])
  link_rounds 100 (any_goals (first | link_simp [«s6/bake-need/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, bakeTest, So.hed, So.tel, consNeed, formula6, caAll_link] | (link_rw («s6/need-fits».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/need-fits@need-ordered».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/bake-need/$/^0/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, genNoun_fold, blob_fold]; done))) | ((try subst_vars) <;> (simp only [forall_need_drop, needFits, bakeAll.eq_1, needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, So.hed, So.tel, Sock.dunno, Sock.toNoun_mk, Sock.toNoun_void, Cape.toNoun, Tag.void, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Prod.exists, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, true_and, and_true, exists_eq_left, exists_eq_right, exists_and_left] at *) <;> (try (repeat link_cases_hyp)) <;> (try subst_vars)) | ((simp only [ite_eq_left ‹Ca.all _ = true›] at *) <;> (try subst_vars)) | ((simp only [ite_eq_right ‹¬Ca.all _ = true›] at *) <;> (try subst_vars)) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, bakeTest, So.hed, So.tel, consNeed, formula6, caAll_link]) <;> try link_simp [«s6/bake-need/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula2_fold_nested, formula5_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, bakeTest, So.hed, So.tel, consNeed, formula6, caAll_link]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, bakeTest, So.hed, So.tel, consNeed, formula6, caAll_link])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, listNoun, bakeTest, So.hed, So.tel, consNeed, formula6, caAll_link]))
  all_goals (try grind)
  )

end Gen.NeedFits
end Link
end Formalization
