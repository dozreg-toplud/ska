import proofs.generated.Link.Held.SecondFact.Common
import proofs.generated.Link.Held.SecondFact.s8_slot_held
import proofs.generated.Link.Held.SecondFact.s8_meet_held
import proofs.generated.Link.Held.SecondFact.s8_edit_held
import proofs.generated.Link.Held.SecondFact.s8_heft_konst

/-
Table `Held`, arm `s8/heft/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/heft/$` knows of the context of its gate. -/
noncomputable abbrev heft_context : Knowledge := Knowledge.slotP store [true, true] «s8/heft/$».row.k

theorem heft_formula : store.env «s8/heft/$».row.f = formula7 := bell7_formula

theorem heft_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s8/heft/$».nomm := heft_formula ▸ «s8/heft/$».runs_nomm lib gul t hx

/-- **The second fact of `+heft`** (generated): on the gate with the sample `[nomm sub]`, the Nock of the pill is `Held.heft`. -/
theorem «s8/heft».link (lib : Lib) {ctx : Noun} (hctx : fits store heft_context ctx) (nomm : Nomm) (sub : Cape) (hl1 : slot? 16383 ctx = some Pill.layer1) :
    ∀ r, Held.heft nomm sub = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C nomm.toNoun sub.toNoun) ctx)) formula7 = some (Tone.zero r.toNoun) := by
  link_no_info (
  (try (
    have h_meet_held : ∀ (a : Cape) (b : Cape) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C a.toNoun b.toNoun) ctx)) formula1
            = some (Tone.zero (Held.meetHeld a b).toNoun) :=
        fun a b gul tr => «s8/meet-held».link lib (ctx := ctx) (by prove_fits!) a b  gul tr
    skip))
  (try (
    have h_heft_konst : ∀ (n : Noun) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C n ctx)) formula6
            = some (Tone.zero (Held.heftKonst n 0).toNoun) :=
        fun n gul tr => «s8/heft-konst».link lib (ctx := ctx) (by prove_fits!) n (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  fun_induction Held.heft nomm sub <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [heft_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/heft/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, unitNoun_link_none, unitNoun_link_some, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/heft/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, unitNoun_link_none, unitNoun_link_some, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/slot-held».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Cape.toNoun, nock_exec, *]; done))) | (link_rw («s8/meet-held».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Cape.toNoun, nock_exec, *]; done))) | (link_rw («s8/edit-held».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Cape.toNoun, nock_exec, *]; done))) | (link_rw («s8/heft-konst».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, unitNoun_link_none, unitNoun_link_some, slotLit]) <;> try link_simp [«s8/heft/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, unitNoun_link_none, unitNoun_link_some, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, unitNoun_link_none, unitNoun_link_some, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, unitNoun_link_none, unitNoun_link_some, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, unitNoun_link_none, unitNoun_link_some, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
