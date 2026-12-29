import proofs.generated.Link.TrimWorker.SecondFact.Common
import proofs.generated.Link.TrimWorker.SecondFact.s5_cut_input_0

/-
Table `TrimWorker`, arm `s5/cut-input/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.TrimWorker
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/cut-input/$` knows of the context of its gate. -/
noncomputable abbrev cut_input_context : Knowledge := Knowledge.slotP store [true, true] «s5/cut-input/$».row.k

theorem cut_input_formula : store.env «s5/cut-input/$».row.f = formula0 := bell0_formula

theorem cut_input_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/cut-input/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s5/cut-input/$».nomm := cut_input_formula ▸ «s5/cut-input/$».runs_nomm lib gul t hx

/-- **The second fact of `+cut-input`** (generated): on the gate with the sample `[n used]`, the Nock of the pill is `Worker.cutLoop`. -/
theorem «s5/cut-input».link (lib : Lib) {ctx : Noun} (hctx : fits store cut_input_context ctx) (n : NeedOrd) (used : FinMap Nat Unit) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ r, Worker.cutLoop (Map := TreapMap Hoon.mugF) (fun i => decide (i ∈ HoonSet.toList used)) n 0 0 HoonMap.empty = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C n.toNoun (Ana.Treap.setNoun used)) ctx)) formula0 = some (Tone.zero (C r.1.toNoun (C (A r.2.1) (C (A r.2.2.1) (HoonMap.toNoun A r.2.2.2))))) := by
  link_no_info (
  intro r he gul tr; intros
  all_goals (try rw [cut_input_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/cut-input/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/cut-input/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit] | (link_rw («s5/cut-input/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]) <;> try link_simp [«s5/cut-input/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimWorker
end Link
end Formalization
