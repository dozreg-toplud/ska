import proofs.generated.Link.Have.SecondFact.Common
import proofs.generated.Link.Have.SecondFact.s8_eval_finalized_0_have

/-
Table `Have`, arm `s8/eval-finalized/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Have
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/eval-finalized/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev eval_finalized_nomm_loop_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s8/eval-finalized/$/^0/$».row.k

theorem eval_finalized_nomm_loop_formula : store.env «s8/eval-finalized/$/^0/$».row.f = formula2 := bell2_formula

theorem eval_finalized_nomm_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s8/eval-finalized/$/^0/$».nomm := eval_finalized_nomm_loop_formula ▸ «s8/eval-finalized/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `nomm-loop` of `+eval-finalized`** (generated), in the call form: on its subject with the variables
`nomm sub code` any nouns that are their encodings, where the model `PokeF.efGo` returns, the Nock of the pill returns its value. -/
theorem «s8/eval-finalized/$/^0».link (lib : Lib) {ctx bat bb : Noun} (code : CodeTab) (sub : Sock) (nomm : Nomm) (hlib : slot? 7 ctx = some Pill.lib) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) (hk_bat : fits store (Knowledge.slotP store [false] «s8/eval-finalized/$/^0/$».row.k) bat) :
    ∀ (rs : Sock × Bool × Bool) (x_nomm x_sub x_code : Noun),
      fits store eval_finalized_nomm_loop_context ctx → PokeF.efGo code.flags sub nomm = some rs →
      x_nomm = nomm.toNoun → x_sub = sub.toNoun → x_code = (codeTabNoun code) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C bat (C x_nomm (C x_sub (C formula3 (C (C bb x_code) ctx))))) formula2
        = some (Tone.zero (C rs.1.toNoun (C (flag rs.2.1) (flag rs.2.2)))) := by
  link_no_info (
  fun_induction PokeF.efGo code.flags sub nomm <;> intro rs x_nomm x_sub x_code hctx he hx_nomm hx_sub hx_code gul tr <;> subst hx_nomm hx_sub hx_code
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    try simp only [andS_eq_some, CodeTab.flags, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at he
    try (repeat' k10_cases)
    try subst_vars)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [eval_finalized_nomm_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/eval-finalized/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, CodeTab.flags, Bake.hintFree, Sock.dunno, hintSafe, Tag.fast, Tag.memo, unitNoun_link_none, unitNoun_link_some, unitNoun, formula7, soKnitFold_link, formula8, formula9, formula10, soPurr_link, formula12, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/eval-finalized/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, CodeTab.flags, Bake.hintFree, Sock.dunno, hintSafe, Tag.fast, Tag.memo, unitNoun_link_none, unitNoun_link_some, unitNoun, formula7, soKnitFold_link, formula8, formula9, formula10, soPurr_link, formula12, slotLit] | (link_rw (soPull_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (soDarn_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/eval-finalized/$/^0/have».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, genNoun_fold, blob_fold]; done))) | (link_rw (gotCode_link lib) (first | assumption | (simp [nock_exec, *]; done))) | k10_cases | (link_rw (foldDark_link lib (f := formula11)) (first | assumption | link_kernel_rfl)) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, CodeTab.flags, Bake.hintFree, Sock.dunno, hintSafe, Tag.fast, Tag.memo, unitNoun_link_none, unitNoun_link_some, unitNoun, formula7, soKnitFold_link, formula8, formula9, formula10, soPurr_link, formula12, slotLit]) <;> try link_simp [«s8/eval-finalized/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, CodeTab.flags, Bake.hintFree, Sock.dunno, hintSafe, Tag.fast, Tag.memo, unitNoun_link_none, unitNoun_link_some, unitNoun, formula7, soKnitFold_link, formula8, formula9, formula10, soPurr_link, formula12, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, CodeTab.flags, Bake.hintFree, Sock.dunno, hintSafe, Tag.fast, Tag.memo, unitNoun_link_none, unitNoun_link_some, unitNoun, formula7, soKnitFold_link, formula8, formula9, formula10, soPurr_link, formula12, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, CodeTab.flags, Bake.hintFree, Sock.dunno, hintSafe, Tag.fast, Tag.memo, unitNoun_link_none, unitNoun_link_some, unitNoun, formula7, soKnitFold_link, formula8, formula9, formula10, soPurr_link, formula12, slotLit]))
  all_goals (try grind)
  )

end Gen.Have
end Link
end Formalization
