import proofs.generated.Link.WorkerRead.SecondFact.Common
import proofs.generated.Link.WorkerRead.SecondFact.s6_lax_out
import proofs.generated.Link.WorkerRead.SecondFact.s6_inter1_to_inter2

/-
Table `WorkerRead`, arm `s6/sure-of/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.WorkerRead
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/sure-of/$` knows of the context of its gate. -/
noncomputable abbrev sure_of_context : Knowledge := Knowledge.slotP store [true, true] «s6/sure-of/$».row.k

theorem sure_of_formula : store.env «s6/sure-of/$».row.f = formula9 := bell9_formula

theorem sure_of_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-of/$».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «s6/sure-of/$».nomm := sure_of_formula ▸ «s6/sure-of/$».runs_nomm lib gul t hx

/-- **The second fact of `+sure-of`** (generated): on the gate with the sample `[sur less]`, the Nock of the pill is `sureOfS`. -/
theorem «s6/sure-of».link (lib : Lib) {ctx : Noun} (hctx : fits store sure_of_context ctx) (sur : SureO S) (less : Cape) (hl2 : slot? 65535 ctx = some Pill.layer2) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, sureOfS sur.ned sur.lok less = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C (C (sureONoun sur) less.toNoun) ctx)) formula9 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have h_i12 := fun (ned : NeedOrd) (lok : S) (less : Cape) (r : I2) (gul : Noun) (tr : Trace) (he : i12 less (I1.mk ned lok []) = some r) => «s6/inter1-to-inter2».link lib (ctx := ctx) (by prove_fits) ned lok less hl2 hl1 r he gul tr
  (try (
    have h_lax_out : ∀ (ned : NeedOrd) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C ned.toNoun (A 1)) ctx)) formula7
            = some (Tone.zero (laxOut false ned).toNoun) :=
        fun ned gul tr => «s6/lax-out».link lib (ctx := ctx) (by prove_fits!) ned  gul tr
    (try simp only [consOrd, uniBoth, flag] at h_lax_out)
    skip))
  intro r he gul tr; obtain ⟨ned, lok⟩ := sur; simp only [sureOfS, Option.map_eq_some_iff] at he; obtain ⟨⟨s, f⟩, hi, rfl⟩ := he; have h := fun gul tr => h_i12 _ _ _ _ gul tr hi; clear hi h_i12; simp only [inter1Noun, inter1Forks, I2.toNoun] at h; intros
  all_goals (try rw [sure_of_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/sure-of/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, I2.sure, I2.toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/sure-of/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, I2.sure, I2.toNoun, slotLit] | (link_rw («s6/lax-out».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rw («s6/inter1-to-inter2».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [inter1Noun, inter1Forks, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, I2.sure, I2.toNoun, slotLit]) <;> try link_simp [«s6/sure-of/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, I2.sure, I2.toNoun, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, I2.sure, I2.toNoun, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, I2.sure, I2.toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, I2.sure, I2.toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.WorkerRead
end Link
end Formalization
