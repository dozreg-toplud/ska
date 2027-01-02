import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_pure

/-
Table `Ev`, arm `s8/ev/jet/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ev
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/ev/jet/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev jet_paz_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true] «s8/ev/jet/$/^1/$».row.k

theorem jet_paz_formula : store.env «s8/ev/jet/$/^1/$».row.f = formula27 := bell27_formula

theorem jet_paz_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/jet/$/^1/$».row.k x) :
    minkR lib gul t x formula27 = nommG lib gul t x «s8/ev/jet/$/^1/$».nomm := jet_paz_formula ▸ «s8/ev/jet/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `paz` of `+jet`** (generated), in the call form: on its subject with the variables
`p all zst bat z b core arm st` any nouns that are their encodings, where the model `evNoJet` returns, the Nock of the pill returns its value. -/
theorem «s8/ev/jet/$/^1».link (lib : Lib) {ctx : Noun} (p : Total.Pax) (all zst bat z b core st : Noun) (arm : Nat) (hhot : slot? 54 ctx = some (A 0)) (hlib : slot? 31 ctx = some Pill.lib) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) :
    ∀ (x_p x_all x_zst x_bat x_z x_b x_core x_arm x_st : Noun),
      fits store jet_paz_context ctx →
      x_p = p.toNoun → x_all = all → x_zst = zst → x_bat = bat → x_z = z → x_b = b → x_core = core → x_arm = (A arm) → x_st = st →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula27 (C x_p (C x_all (C x_zst (C x_bat (C x_z (C x_b (C formula28 (C (C x_core (C x_arm x_st)) ctx))))))))) formula27
        = some (Tone.zero (flag (evNoJet p))) := by
  link_no_info (
  fun_induction evNoJet p <;> intro x_p x_all x_zst x_bat x_z x_b x_core x_arm x_st hctx hx_p hx_all hx_zst hx_bat hx_z hx_b hx_core hx_arm hx_st gul tr <;> subst hx_p hx_all hx_zst hx_bat hx_z hx_b hx_core hx_arm hx_st
  all_goals (
    (try (
      have h_pure : ∀ (p : Noun) (arm : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula25 (C (C p (A arm)) ctx)) formula25
              = some (Tone.zero (flag (evNotPure p))) :=
          fun p arm gul tr => «s8/ev/pure».link lib (ctx := ctx) (by prove_fits!) p arm (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [evNotPure] at h_pure)
      skip)))
  all_goals (try rw [jet_paz_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/jet/$/^1/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Total.Pax.toNoun_mk, listNoun, evNoJet_false, evNotPure, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/jet/$/^1/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Total.Pax.toNoun_mk, listNoun, evNoJet_false, evNotPure, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/ev/pure».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Total.Pax.toNoun_mk, listNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Total.Pax.toNoun_mk, listNoun, evNoJet_false, evNotPure, slotLit]) <;> try link_simp [«s8/ev/jet/$/^1/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, Total.Pax.toNoun_mk, listNoun, evNoJet_false, evNotPure, slotLit]) | link_context | link_split_if | (link_stuck [Total.Pax.toNoun_mk, listNoun, evNoJet_false, evNotPure, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Total.Pax.toNoun_mk, listNoun, evNoJet_false, evNotPure, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization
