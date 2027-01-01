import proofs.generated.Link.SoftEmit.SecondFact.Common
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_flatten_need

/-
Table `SoftEmit`, arm `s6/comp/$/soft-emit/$/^7/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftEmit
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/soft-emit/$/^7/$` knows of the context of its gate. -/
noncomputable abbrev soft_emit_flat_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] «s6/comp/$/soft-emit/$/^7/$».row.k

theorem soft_emit_flat_formula : store.env «s6/comp/$/soft-emit/$/^7/$».row.f = formula40 := bell40_formula

theorem soft_emit_flat_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^7/$».row.k x) :
    minkR lib gul t x formula40 = nommG lib gul t x «s6/comp/$/soft-emit/$/^7/$».nomm := soft_emit_flat_formula ▸ «s6/comp/$/soft-emit/$/^7/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `flat` of `+soft-emit`** (generated), in the call form: on its subject with the variables
`ned` any nouns that are their encodings, where the model `flattenNeed` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/soft-emit/$/^7».link (lib : Lib) {ctx q0 r0 fl1 fl0 pes0 wkr0 kn0 tom0 flg lat0 hd0 tr0 op0 cu0 ax0 os0 : Noun} (ned : Need) (hl2 : slot? 1048575 ctx = some Pill.layer2) (hk_flg : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, false] «s6/comp/$/soft-emit/$/^7/$».row.k) flg) :
    ∀ (x_ned : Noun),
      fits store soft_emit_flat_context ctx →
      x_ned = (needNoun ned) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula40 (C (C q0 (C r0 x_ned)) (C fl1 (C fl0 (C pes0 (C wkr0 (C kn0 (C tom0 (C flg (C lat0 (C hd0 (C tr0 (C op0 (C cu0 (C ax0 (C formula42 (C os0 ctx))))))))))))))))) formula40
        = some (Tone.zero (listNoun A (flattenNeed ned))) := by
  link_no_info (
  intro x_ned hctx hx_ned gul tr; subst hx_ned; unfold flattenNeed
  all_goals (
    (try (
      have h_flatten_need : ∀ (ned : Need) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C (needNoun ned) ctx)) formula6
              = some (Tone.zero (listNoun A (flattenNeed ned))) :=
          fun ned gul tr => «s6/comp/$/flatten-need».link lib (ctx := ctx) (by prove_fits!) ned (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      skip)))
  all_goals (try rw [soft_emit_flat_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/soft-emit/$/^7/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/soft-emit/$/^7/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, slotLit] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/comp/$/flatten-need».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (rw [← flattenNeed.eq_def]) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, slotLit]) <;> try link_simp [«s6/comp/$/soft-emit/$/^7/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, slotLit]) | link_context | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization
