import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_look_ord_0
import proofs.generated.Link.Inter.SecondFact.s6_looks

/-
Table `Inter`, arm `s6/look-ord/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inter
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/look-ord/$` knows of the context of its gate. -/
noncomputable abbrev look_ord_context : Knowledge := Knowledge.slotP store [true, true] «s6/look-ord/$».row.k

theorem look_ord_formula : store.env «s6/look-ord/$».row.f = formula4 := bell4_formula

theorem look_ord_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s6/look-ord/$».nomm := look_ord_formula ▸ «s6/look-ord/$».runs_nomm lib gul t hx

/-- **The second fact of `+look-ord`** (generated): on the gate with the sample `[sur]`, the Nock of the pill is `lookOrd`. -/
theorem «s6/look-ord».link (lib : Lib) {ctx : Noun} (hctx : fits store look_ord_context ctx) (sur : SureO S) (hl2 : slot? 65535 ctx = some Pill.layer2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, lookOrd sur.ned sur.lok = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (sureONoun sur) ctx)) formula4 = some (Tone.zero r.toNoun) := by
  link_no_info (
  (try (
    have h_looks : ∀ (lok : S) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (HoonSet.toNoun lok) ctx)) formula3
            = some (Tone.zero (listNoun A (looks lok))) :=
        fun lok gul tr => «s6/looks».link lib (ctx := ctx) (by prove_fits!) lok (by first | assumption | (simp [nock_exec, *]; done)) (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  unfold lookOrd; intro r he gul tr
  all_goals (try rw [look_ord_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/look-ord/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula51, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/look-ord/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula51, slotLit] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/looks».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw (roll_link lib (pn := fun (p : Nat) => (A p)) (toN := fun s : NeedOrd => s.toNoun) (gf := fun (p : Nat) (s : NeedOrd) => SkaModel.Comp.lookStep s p) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s' hi h gul tr; exact «s6/look-ord/$/^0».link lib (p) (s) hl2 hl1 s' _ _ (by prove_fits_door) h rfl rfl gul tr) | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, flag, HoonSet.toNoun_empty]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula51, slotLit]) <;> try link_simp [«s6/look-ord/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula51, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula51, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula51, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, formula51, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization
