import proofs.generated.Link.RunShape.SecondFact.Common
import proofs.generated.Link.RunShape.SecondFact.s8_safe_nomm

/-
Table `RunShape`, arm `s8/safe-fol-fol/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RunShape
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/safe-fol-fol/$` knows of the context of its gate. -/
noncomputable abbrev safe_fol_fol_context : Knowledge := Knowledge.slotP store [true, true] «s8/safe-fol-fol/$».row.k

theorem safe_fol_fol_formula : store.env «s8/safe-fol-fol/$».row.f = formula28 := bell28_formula

theorem safe_fol_fol_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-fol-fol/$».row.k x) :
    minkR lib gul t x formula28 = nommG lib gul t x «s8/safe-fol-fol/$».nomm := safe_fol_fol_formula ▸ «s8/safe-fol-fol/$».runs_nomm lib gul t hx

/-- **The second fact of `+safe-fol-fol`** (generated): on the gate with the sample `[nomm]`, the Nock of the pill is `safeFolFol`. -/
theorem «s8/safe-fol-fol».link (lib : Lib) {ctx : Noun} (hctx : fits store safe_fol_fol_context ctx) (nomm : Nomm) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula28 (C nomm.toNoun ctx)) formula28
      = some (Tone.zero (flag (safeFolFol nomm))) := by
  link_no_info (
  (try (
    have h_safe_nomm : ∀ (nomm : Nomm) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula27 (C nomm.toNoun ctx)) formula27
            = some (Tone.zero (flag (safeNomm nomm))) :=
        fun nomm gul tr => «s8/safe-nomm».link lib (ctx := ctx) (by prove_fits!) nomm  gul tr
    (try simp only [hintSafeMemo, hintSafe, stopTag, Tag.memo] at h_safe_nomm)
    skip))
  fun_induction safeFolFol nomm <;> intros
  all_goals (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo])
  all_goals (try rw [safe_fol_fol_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/safe-fol-fol/$».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row86/».nomm, «row87/».nomm, «row88/».nomm, «row89/».nomm, «row137/».nomm, «row138/».nomm, formula0_fold, formula1_fold, formula85_fold, formula89_fold, formula2_fold, formula88_fold, formula3_fold, formula87_fold, formula4_fold, formula86_fold, formula5_fold, formula84_fold, formula6_fold, formula7_fold, formula83_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula79_fold, formula80_fold, formula81_fold, formula82_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula50_fold, formula51_fold, formula75_fold, formula52_fold, formula53_fold, formula54_fold, formula55_fold, formula56_fold, formula73_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula64_fold, formula65_fold, formula130_fold, formula66_fold, formula67_fold, formula68_fold, formula133_fold, formula69_fold, formula70_fold, formula71_fold, formula72_fold, formula135_fold, formula136_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula64_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo])
  link_rounds 40 (any_goals (first | link_simp [«s8/safe-fol-fol/$».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row86/».nomm, «row87/».nomm, «row88/».nomm, «row89/».nomm, «row137/».nomm, «row138/».nomm, formula0_fold, formula1_fold, formula85_fold, formula89_fold, formula2_fold, formula88_fold, formula3_fold, formula87_fold, formula4_fold, formula86_fold, formula5_fold, formula84_fold, formula6_fold, formula7_fold, formula83_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula79_fold, formula80_fold, formula81_fold, formula82_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula50_fold, formula51_fold, formula75_fold, formula52_fold, formula53_fold, formula54_fold, formula55_fold, formula56_fold, formula73_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula64_fold, formula65_fold, formula130_fold, formula66_fold, formula67_fold, formula68_fold, formula133_fold, formula69_fold, formula70_fold, formula71_fold, formula72_fold, formula135_fold, formula136_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula64_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo] | (rw [row73_runs_nomm lib _ _ (by prove_fits)]) | (rw [row75_runs_nomm lib _ _ (by prove_fits)]) | (rw [row76_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row79_runs_nomm lib _ _ (by prove_fits)]) | (rw [row80_runs_nomm lib _ _ (by prove_fits)]) | (rw [row81_runs_nomm lib _ _ (by prove_fits)]) | (rw [row82_runs_nomm lib _ _ (by prove_fits)]) | (rw [row83_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row85_runs_nomm lib _ _ (by prove_fits)]) | (rw [row86_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row89_runs_nomm lib _ _ (by prove_fits)]) | (rw [row137_runs_nomm lib _ _ (by prove_fits)]) | (rw [row138_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/safe-nomm».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo]) <;> try link_simp [«s8/safe-fol-fol/$».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row86/».nomm, «row87/».nomm, «row88/».nomm, «row89/».nomm, «row137/».nomm, «row138/».nomm, formula0_fold, formula1_fold, formula85_fold, formula89_fold, formula2_fold, formula88_fold, formula3_fold, formula87_fold, formula4_fold, formula86_fold, formula5_fold, formula84_fold, formula6_fold, formula7_fold, formula83_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula79_fold, formula80_fold, formula81_fold, formula82_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula50_fold, formula51_fold, formula75_fold, formula52_fold, formula53_fold, formula54_fold, formula55_fold, formula56_fold, formula73_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula64_fold, formula65_fold, formula130_fold, formula66_fold, formula67_fold, formula68_fold, formula133_fold, formula69_fold, formula70_fold, formula71_fold, formula72_fold, formula135_fold, formula136_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula64_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo]) | link_context | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, hintSafeMemo, hintSafe, stopTag, Tag.memo]))
  all_goals (try grind)
  )

end Gen.RunShape
end Link
end Formalization
