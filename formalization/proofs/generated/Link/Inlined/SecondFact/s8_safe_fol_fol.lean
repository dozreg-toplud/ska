import proofs.generated.Link.Inlined.SecondFact.Common
import proofs.generated.Link.Inlined.SecondFact.s8_safe_nomm

/-
Table `Inlined`, arm `s8/safe-fol-fol/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/safe-fol-fol/$` knows of the context of its gate. -/
noncomputable abbrev safe_fol_fol_context : Knowledge := Knowledge.slotP store [true, true] «s8/safe-fol-fol/$».row.k

theorem safe_fol_fol_formula : store.env «s8/safe-fol-fol/$».row.f = formula3 := bell3_formula

theorem safe_fol_fol_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-fol-fol/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s8/safe-fol-fol/$».nomm := safe_fol_fol_formula ▸ «s8/safe-fol-fol/$».runs_nomm lib gul t hx

/-- **The second fact of `+safe-fol-fol`** (generated): on the gate with the sample `[nomm]`, the Nock of the pill is `safeFolFol`. -/
theorem «s8/safe-fol-fol».link (lib : Lib) {ctx : Noun} (hctx : fits store safe_fol_fol_context ctx) (nomm : Nomm) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C nomm.toNoun ctx)) formula3
      = some (Tone.zero (flag (safeFolFol nomm))) := by
  link_no_info (
  (try (
    have h_safe_nomm : ∀ (nomm : Nomm) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C nomm.toNoun ctx)) formula2
            = some (Tone.zero (flag (safeNomm nomm))) :=
        fun nomm gul tr => «s8/safe-nomm».link lib (ctx := ctx) (by prove_fits!) nomm  gul tr
    (try simp only [hintSafeMemo, hintSafe, stopTag, Tag.memo] at h_safe_nomm)
    skip))
  fun_induction safeFolFol nomm <;> intros
  all_goals (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo])
  all_goals (try rw [safe_fol_fol_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/safe-fol-fol/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo])
  link_rounds 40 (any_goals (first | link_simp [«s8/safe-fol-fol/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo] | (link_rw («s8/safe-nomm».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo]) <;> try link_simp [«s8/safe-fol-fol/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo]))
  all_goals (try grind)
  )

end Gen.Inlined
end Link
end Formalization
