import proofs.generated.Link.Inlined.SecondFact.Common
import proofs.generated.Link.Inlined.SecondFact.s6_nomm_size_0

/-
Table `Inlined`, arm `s6/nomm-size/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inlined
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/nomm-size/$` knows of the context of its gate. -/
noncomputable abbrev nomm_size_context : Knowledge := Knowledge.slotP store [true, true] «s6/nomm-size/$».row.k

theorem nomm_size_formula : store.env «s6/nomm-size/$».row.f = formula1 := bell1_formula

theorem nomm_size_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-size/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s6/nomm-size/$».nomm := nomm_size_formula ▸ «s6/nomm-size/$».runs_nomm lib gul t hx

/-- **The second fact of `+nomm-size`** (generated): on the gate with the sample `[nomm]`, the Nock of the pill is `Total.nommSizeGo`. -/
theorem «s6/nomm-size».link (lib : Lib) {ctx : Noun} (hctx : fits store nomm_size_context ctx) (nomm : Nomm) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C nomm.toNoun ctx)) formula1
      = some (Tone.zero (A (Total.nommSizeGo nomm 0))) := by
  link_no_info (
  intros
  all_goals (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit])
  all_goals (try rw [nomm_size_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/nomm-size/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/nomm-size/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit] | (link_rw («s6/nomm-size/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit]) <;> try link_simp [«s6/nomm-size/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.Inlined
end Link
end Formalization
