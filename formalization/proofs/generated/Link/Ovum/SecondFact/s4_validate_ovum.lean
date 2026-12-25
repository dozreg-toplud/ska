import proofs.generated.Link.Ovum.SecondFact.Common

/-
Table `Ovum`, arm `s4/validate-ovum/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ovum
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s4/validate-ovum/$` knows of the context of its gate. -/
noncomputable abbrev validate_ovum_context : Knowledge := Knowledge.slotP store [true, true] «s4/validate-ovum/$».row.k

theorem validate_ovum_formula : store.env «s4/validate-ovum/$».row.f = formula0 := bell0_formula

theorem validate_ovum_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s4/validate-ovum/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s4/validate-ovum/$».nomm := validate_ovum_formula ▸ «s4/validate-ovum/$».runs_nomm lib gul t hx

/-- **The second fact of `+validate-ovum`** (generated): on the gate with the sample `[n]`, the Nock of the pill is `validOvum?`. -/
theorem «s4/validate-ovum».link (lib : Lib) {ctx : Noun} (hctx : fits store validate_ovum_context ctx) (n : Noun) :
    ∀ r, validOvum? n = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C n ctx)) formula0 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have hf : formula0 = vovumBat := (by kernel_rfl)
  rw [hf]
  intro r he gul tr; exact minkR_of_nock lib gul tr (validOvum_nock ⟨slot_of_fits (mkStore_ok _) hctx 84 _ (by rfl) (by kernel_rfl), slot_of_fits (mkStore_ok _) hctx 343 _ (by rfl) (by kernel_rfl), slot_of_fits (mkStore_ok _) hctx 685 _ (by rfl) (by kernel_rfl), (by obtain ⟨y, hy, hyd⟩ := slot_some_of_fits (mkStore_ok _) (ax := 524287) (by rfl) (by rfl) hctx; exact ⟨y, hy, slot_of_fits (mkStore_ok _) hyd 1407 _ (by rfl) (by kernel_rfl), slot_of_fits (mkStore_ok _) hyd 1406 _ (by rfl) (by kernel_rfl)⟩), (by obtain ⟨y, hy, hyd⟩ := slot_some_of_fits (mkStore_ok _) (ax := 262143) (by rfl) (by rfl) hctx; exact ⟨y, hy, slot_of_fits (mkStore_ok _) hyd 48893 _ (by rfl) (by kernel_rfl)⟩), (by obtain ⟨y, hy, hyd⟩ := slot_some_of_fits (mkStore_ok _) (ax := 511) (by rfl) (by rfl) hctx; exact ⟨y, hy, slot_of_fits (mkStore_ok _) hyd 11 _ (by rfl) (by kernel_rfl), slot_of_fits (mkStore_ok _) hyd 10 _ (by rfl) (by kernel_rfl)⟩)⟩ he) -- ; intros
  all_goals (try rw [validate_ovum_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s4/validate-ovum/$».nomm, formula0_fold, formula1_fold, formula2_fold, Ovum.toNoun_full, Ovum.toNoun_dire, Ovum.toNoun_fast])
  link_rounds 40 (any_goals (first | link_simp [«s4/validate-ovum/$».nomm, formula0_fold, formula1_fold, formula2_fold, Ovum.toNoun_full, Ovum.toNoun_dire, Ovum.toNoun_fast] | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Ovum.toNoun_full, Ovum.toNoun_dire, Ovum.toNoun_fast]) <;> try link_simp [«s4/validate-ovum/$».nomm, formula0_fold, formula1_fold, formula2_fold, Ovum.toNoun_full, Ovum.toNoun_dire, Ovum.toNoun_fast]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Ovum.toNoun_full, Ovum.toNoun_dire, Ovum.toNoun_fast])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Ovum.toNoun_full, Ovum.toNoun_dire, Ovum.toNoun_fast])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Ovum.toNoun_full, Ovum.toNoun_dire, Ovum.toNoun_fast]))
  all_goals (try grind)
  )

end Gen.Ovum
end Link
end Formalization
