import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_rets_size

/-
Table `Forms`, arm `s6/rets-trim/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Forms
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/rets-trim/$` knows of the context of its gate. -/
noncomputable abbrev rets_trim_context : Knowledge := Knowledge.slotP store [true, true] «s6/rets-trim/$».row.k

theorem rets_trim_formula : store.env «s6/rets-trim/$».row.f = formula7 := bell7_formula

theorem rets_trim_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-trim/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s6/rets-trim/$».nomm := rets_trim_formula ▸ «s6/rets-trim/$».runs_nomm lib gul t hx

/-- **The second fact of `+rets-trim`** (generated): on the gate with the sample `[r_ n]`, the Nock of the pill is `retsTrim`. -/
theorem «s6/rets-trim».link (lib : Lib) {ctx : Noun} (hctx : fits store rets_trim_context ctx) (r_ : Rets) (n : Nat) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C r_.toNoun (A n)) ctx)) formula7
      = some (Tone.zero (retsTrim r_ n).toNoun) := by
  link_no_info (
  have h_sub := fun (p : Rets) (n : Nat) (h : 2 ≤ n) (gul : Noun) (tr : Trace) => (show minkR lib gul tr (C Pill.sub.battery (C (C (A n) (A (retsTrim p (n - 1)).size)) Pill.layer1)) Pill.sub.battery = some (Tone.zero (A (n - (retsTrim p (n - 1)).size))) from sub_link lib _ _ _ _ (by have := retsTrim_size_le p (n - 1); omega))
  (try (
    have h_rets_size : ∀ (r_ : Rets) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C r_.toNoun ctx)) formula6
            = some (Tone.zero (A (Rets.size r_))) :=
        fun r_ gul tr => «s6/rets-size».link lib (ctx := ctx) (by prove_fits!) r_ (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    skip))
  fun_induction retsTrim r_ n <;> intros
  all_goals (try link_norm [Rets.toNoun, Tag.formC, formula29, formula39, lth_link, formula40, slotLit])
  all_goals (try rw [rets_trim_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-trim/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Rets.toNoun, Tag.formC, formula29, formula39, lth_link, formula40, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-trim/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Rets.toNoun, Tag.formC, formula29, formula39, lth_link, formula40, slotLit] | (link_rw (dec_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw (sub_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/rets-size».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Rets.toNoun, Tag.formC, nock_exec, *]; done))) | (link_rw (h_sub) (first | assumption | omega)) | (link_peek <;> (try link_norm [Rets.toNoun, Tag.formC, formula29, formula39, lth_link, formula40, slotLit]) <;> try link_simp [«s6/rets-trim/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Rets.toNoun, Tag.formC, formula29, formula39, lth_link, formula40, slotLit]) | link_context | link_split_if | (link_stuck [Rets.toNoun, Tag.formC, formula29, formula39, lth_link, formula40, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Rets.toNoun, Tag.formC, formula29, formula39, lth_link, formula40, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization
