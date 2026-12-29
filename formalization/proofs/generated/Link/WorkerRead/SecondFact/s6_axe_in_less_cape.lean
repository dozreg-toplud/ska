import proofs.generated.Link.WorkerRead.SecondFact.Common
import proofs.generated.Link.WorkerRead.SecondFact.s6_axe_in_less_cape_0

/-
Table `WorkerRead`, arm `s6/axe-in-less-cape/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/axe-in-less-cape/$` knows of the context of its gate. -/
noncomputable abbrev axe_in_less_cape_context : Knowledge := Knowledge.slotP store [true, true] «s6/axe-in-less-cape/$».row.k

theorem axe_in_less_cape_formula : store.env «s6/axe-in-less-cape/$».row.f = formula6 := bell6_formula

theorem axe_in_less_cape_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/axe-in-less-cape/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s6/axe-in-less-cape/$».nomm := axe_in_less_cape_formula ▸ «s6/axe-in-less-cape/$».runs_nomm lib gul t hx

/-- **The second fact of `+axe-in-less-cape`** (generated): on the gate with the sample `[axe less]`, the Nock of the pill is `axeInLessCape`. -/
theorem «s6/axe-in-less-cape».link (lib : Lib) {ctx : Noun} (hctx : fits store axe_in_less_cape_context ctx) (axe : Nat) (less : Cape) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, axeInLessCape axe less = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C (C (A axe) less.toNoun) ctx)) formula6 = some (Tone.zero (flag r)) := by
  link_no_info (
  unfold axeInLessCape; intro r he gul tr
  all_goals (try rw [axe_in_less_cape_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/axe-in-less-cape/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, Cape.toNoun, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/axe-in-less-cape/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, Cape.toNoun, slotLit] | (link_rw («s6/axe-in-less-cape/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Cape.toNoun, nock_exec, *]; done) | (first | omega | assumption | (apply hmp; omega)))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Cape.toNoun, slotLit]) <;> try link_simp [«s6/axe-in-less-cape/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, Cape.toNoun, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Cape.toNoun, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Cape.toNoun, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Cape.toNoun, slotLit]))
  all_goals (try grind)
  )

end Gen.WorkerRead
end Link
end Formalization
