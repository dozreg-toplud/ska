import proofs.generated.Link.NaryShape.SecondFact.Common
import proofs.generated.Link.NaryShape.SecondFact.s6_need_soft

/-
Table `NaryShape`, arm `s6/lay-fits-local/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/lay-fits-local/$` knows of the context of its gate. -/
noncomputable abbrev lay_fits_local_context : Knowledge := Knowledge.slotP store [true, true] «s6/lay-fits-local/$».row.k

theorem lay_fits_local_formula : store.env «s6/lay-fits-local/$».row.f = formula4 := bell4_formula

theorem lay_fits_local_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-fits-local/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s6/lay-fits-local/$».nomm := lay_fits_local_formula ▸ «s6/lay-fits-local/$».runs_nomm lib gul t hx

/-- **The second fact of `+lay-fits-local`** (generated): on the gate with the sample `[v t sur k]`, the Nock of the pill is `layFitsLocal`. -/
theorem «s6/lay-fits-local».link (lib : Lib) {ctx : Noun} (hctx : fits store lay_fits_local_context ctx) (v : Lay) (t : NeedOrd) (sur : NeedOrd) (k : Sock) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, layFitsLocal v t sur k = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (C (layNoun v) (C t.toNoun (C sur.toNoun k.toNoun))) ctx)) formula4 = some (Tone.zero (flag r)) := by
  link_no_info (
  fun_induction layFitsLocal v t sur k <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [lay_fits_local_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/lay-fits-local/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula27_fold, formula13_fold, layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, andB, flag, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/lay-fits-local/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula27_fold, formula13_fold, layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, andB, flag, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit] | (link_rw («s6/need-soft».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_peek <;> (try link_norm [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, andB, flag, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]) <;> try link_simp [«s6/lay-fits-local/$».nomm, formula0_fold, formula2_fold, formula20_fold, formula1_fold, formula21_fold, formula22_fold, formula23_fold, formula5_fold, formula3_fold, formula9_fold, formula4_fold, formula14_fold, formula6_fold, formula12_fold, formula7_fold, formula8_fold, formula11_fold, formula27_fold, formula13_fold, layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, andB, flag, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, andB, flag, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, andB, flag, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [layNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, andB, flag, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]))
  all_goals (try grind)

  all_goals
    rename_i a b sur k gul tr w left hw
    have h := «s6/need-soft».link lib (ctx := ctx) (by prove_fits) (.pair a b) sur k hl1 _ left gul tr
    erw [h]
    rfl
  )

end Gen.NaryShape
end Link
end Formalization
