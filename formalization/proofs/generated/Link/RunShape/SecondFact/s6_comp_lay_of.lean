import proofs.generated.Link.RunShape.SecondFact.Common
import proofs.generated.Link.RunShape.SecondFact.s6_lay_join
import proofs.generated.Link.RunShape.SecondFact.s6_lay_slot
import proofs.generated.Link.RunShape.SecondFact.s6_lay_edit

/-
Table `RunShape`, arm `s6/comp/$/lay-of/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/lay-of/$` knows of the context of its gate. -/
noncomputable abbrev lay_of_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/lay-of/$».row.k

theorem lay_of_formula : store.env «s6/comp/$/lay-of/$».row.f = formula20 := bell20_formula

theorem lay_of_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lay-of/$».row.k x) :
    minkR lib gul t x formula20 = nommG lib gul t x «s6/comp/$/lay-of/$».nomm := lay_of_formula ▸ «s6/comp/$/lay-of/$».runs_nomm lib gul t hx

/-- **The second fact of `+lay-of`** (generated): on the gate with the sample `[nomm sub]`, the Nock of the pill is `layOf`. -/
theorem «s6/comp/$/lay-of».link (lib : Lib) {ctx : Noun} (hctx : fits store lay_of_context ctx) (nomm : Nomm) (sub : Lay) (hl1 : slot? 2097151 ctx = some Pill.layer1) :
    ∀ r, layOf nomm sub = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula20 (C (C nomm.toNoun (layNoun sub)) ctx)) formula20 = some (Tone.zero (layNoun r)) := by
  link_no_info (
  (try (
    have h_lay_join : ∀ (x0 x1 : Noun), LayIs x0 → LayIs x1 → ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula17 (C (C x0 x1) ctx)) formula17 = some (Tone.zero (layNoun (layJoin (layDec x0) (layDec x1)))) := by
        intro x0 x1 h0 h1 gul tr
        have h := «s6/lay-join».link lib (ctx := ctx) (by prove_fits!) (layDec x0) (layDec x1) gul tr
        rw [show (layNoun (layDec x0)) = x0 from h0, show (layNoun (layDec x1)) = x1 from h1] at h
        exact h
    skip))
  (try (
    have h_lay_slot : ∀ (a : Lay) (axe : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula18 (C (C (layNoun a) (A axe)) ctx)) formula18
            = some (Tone.zero (layNoun (laySlot a axe))) :=
        fun a axe gul tr => «s6/lay-slot».link lib (ctx := ctx) (by prove_fits!) a axe (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  fun_induction layOf nomm sub <;> intros <;> (try simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at *) <;> (try contradiction) <;> (try (repeat link_cases_hyp)) <;> (try (repeat link_induction_hyp)); intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [lay_of_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/lay-of/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/lay-of/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun] | (rw [row69_runs_nomm lib _ _ (by prove_fits)]) | (rw [row71_runs_nomm lib _ _ (by prove_fits)]) | (rw [row72_runs_nomm lib _ _ (by prove_fits)]) | (rw [row73_runs_nomm lib _ _ (by prove_fits)]) | (rw [row75_runs_nomm lib _ _ (by prove_fits)]) | (rw [row76_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row78_runs_nomm lib _ _ (by prove_fits)]) | (rw [row79_runs_nomm lib _ _ (by prove_fits)]) | (rw [row80_runs_nomm lib _ _ (by prove_fits)]) | (rw [row81_runs_nomm lib _ _ (by prove_fits)]) | (rw [row82_runs_nomm lib _ _ (by prove_fits)]) | (rw [row83_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row85_runs_nomm lib _ _ (by prove_fits)]) | (rw [row133_runs_nomm lib _ _ (by prove_fits)]) | (rw [row134_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/lay-join».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [layNoun, nock_exec, *]; done) | (first | omega | assumption | (simp; done)))) | (link_rw («s6/lay-slot».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [layNoun, nock_exec, *]; done) | (first | omega | (apply hmp; omega)) | (first | omega | assumption | (simp; done)))) | (link_rw («s6/lay-edit».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [layNoun, nock_exec, *]; done) | (first | omega | assumption | (simp; done)))) | (rw [h_lay_join _ _ (by simp [LayIs, layDec, layDec_layNoun, layIs_layNoun, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun]) (by simp [LayIs, layDec, layDec_layNoun, layIs_layNoun, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun])]) | (link_peek <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun]) <;> try link_simp [«s6/comp/$/lay-of/$».nomm, «row69/».nomm, «row71/».nomm, «row72/».nomm, «row73/».nomm, «row75/».nomm, «row76/».nomm, «row77/».nomm, «row78/».nomm, «row79/».nomm, «row80/».nomm, «row81/».nomm, «row82/».nomm, «row83/».nomm, «row84/».nomm, «row85/».nomm, «row133/».nomm, «row134/».nomm, formula0_fold, formula1_fold, formula81_fold, formula85_fold, formula2_fold, formula84_fold, formula3_fold, formula83_fold, formula4_fold, formula82_fold, formula5_fold, formula80_fold, formula6_fold, formula7_fold, formula79_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula75_fold, formula76_fold, formula77_fold, formula78_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula48_fold, formula49_fold, formula71_fold, formula50_fold, formula51_fold, formula52_fold, formula53_fold, formula54_fold, formula69_fold, formula55_fold, formula56_fold, formula57_fold, formula58_fold, formula59_fold, formula60_fold, formula61_fold, formula62_fold, formula63_fold, formula127_fold, formula64_fold, formula65_fold, formula66_fold, formula129_fold, formula130_fold, formula67_fold, formula68_fold, formula131_fold, formula132_fold, formula2_canon, formula3_canon, formula4_canon, formula5_canon, formula62_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun]) | link_context | (link_hyp_split <;> (try link_norm [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, layNoun, slotLit, layDec, layDec_layNoun, layIs_layNoun]))
  all_goals (try grind)
  )

end Gen.RunShape
end Link
end Formalization
