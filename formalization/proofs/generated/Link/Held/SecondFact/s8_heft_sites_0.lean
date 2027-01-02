import proofs.generated.Link.Held.SecondFact.Common
import proofs.generated.Link.Held.SecondFact.s8_heft

/-
Table `Held`, arm `s8/heft-sites/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Held
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/heft-sites/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev heft_sites_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s8/heft-sites/$/^0/$».row.k

theorem heft_sites_trap_formula : store.env «s8/heft-sites/$/^0/$».row.f = formula8 := bell8_formula

theorem heft_sites_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-sites/$/^0/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s8/heft-sites/$/^0/$».nomm := heft_sites_trap_formula ▸ «s8/heft-sites/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+heft-sites`** (generated), in the call form: on its subject with the variables
`nomm own out hub fub` any nouns that are their encodings, where the model `heftSitesH` returns, the Nock of the pill returns its value. -/
theorem «s8/heft-sites/$/^0».link (lib : Lib) {ctx : Noun} (nomm : Nomm) (own : Cape) (out : List (Bell × Cape × Cape)) (hub : Cape) (fub : Cape) (hl1 : slot? 16383 ctx = some Pill.layer1) :
    ∀ (rs : List (Bell × Cape × Cape)) (x_nomm x_own x_out x_hub x_fub : Noun),
      fits store heft_sites_trap_context ctx → heftSitesH nomm hub fub out = some rs →
      x_nomm = nomm.toNoun → x_own = own.toNoun → x_out = (listNoun (fun x => (C x.1.toNoun (C x.2.1.toNoun x.2.2.toNoun))) out) → x_hub = hub.toNoun → x_fub = fub.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C x_fub (C x_hub (C x_out (C formula9 (C (C x_nomm x_own) ctx)))))) formula8
        = some (Tone.zero (listNoun (fun x => (C x.1.toNoun (C x.2.1.toNoun x.2.2.toNoun))) rs)) := by
  link_no_info (
  fun_induction heftSitesH nomm hub fub out <;> intro rs x_nomm x_own x_out x_hub x_fub hctx he hx_nomm hx_own hx_out hx_hub hx_fub gul tr <;> subst hx_nomm hx_own hx_out hx_hub hx_fub
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [heft_sites_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/heft-sites/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, unitNoun_link_none, unitNoun_link_some, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/heft-sites/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, unitNoun_link_none, unitNoun_link_some, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/heft».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, unitNoun_link_none, unitNoun_link_some, slotLit]) <;> try link_simp [«s8/heft-sites/$/^0/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, unitNoun_link_none, unitNoun_link_some, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, unitNoun_link_none, unitNoun_link_some, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, unitNoun_link_none, unitNoun_link_some, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
