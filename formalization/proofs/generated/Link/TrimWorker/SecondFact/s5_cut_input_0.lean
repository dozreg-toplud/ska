import proofs.generated.Link.TrimWorker.SecondFact.Common

/-
Table `TrimWorker`, arm `s5/cut-input/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/cut-input/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev cut_input_cut_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/cut-input/$/^0/$».row.k

theorem cut_input_cut_formula : store.env «s5/cut-input/$/^0/$».row.f = formula1 := bell1_formula

theorem cut_input_cut_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/cut-input/$/^0/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s5/cut-input/$/^0/$».nomm := cut_input_cut_formula ▸ «s5/cut-input/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `cut` of `+cut-input`** (generated), in the call form: on its subject with the variables
`n used r w ren` any nouns that are their encodings, where the model `Worker.cutLoop` returns, the Nock of the pill returns its value. -/
theorem «s5/cut-input/$/^0».link (lib : Lib) {ctx : Noun} (n : NeedOrd) (used : FinMap Nat Unit) (r : Nat) (w : Nat) (ren : TreapMap Hoon.mugF Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : NeedOrd × Nat × Nat × TreapMap Hoon.mugF Nat) (x_n x_used x_r x_w x_ren : Noun),
      fits store cut_input_cut_context ctx → Worker.cutLoop (fun i => decide (i ∈ HoonSet.toList used)) n r w ren = some rs →
      x_n = n.toNoun → x_used = (Ana.Treap.setNoun used) → x_r = (A r) → x_w = (A w) → x_ren = (HoonMap.toNoun A ren) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C x_r (C x_w x_ren)) (C formula0 (C (C x_n x_used) ctx)))) formula1
        = some (Tone.zero (C rs.1.toNoun (C (A rs.2.1) (C (A rs.2.2.1) (HoonMap.toNoun A rs.2.2.2))))) := by
  link_no_info (
  fun_induction Worker.cutLoop (fun i => decide (i ∈ HoonSet.toList used)) n r w ren <;> intro rs x_n x_used x_r x_w x_ren hctx he hx_n hx_used hx_r hx_w hx_ren gul tr <;> subst hx_n hx_used hx_r hx_w hx_ren
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [cut_input_cut_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/cut-input/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, consOrd, formula12, hasIn_link, hasInT_link, formula15, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/cut-input/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, consOrd, formula12, hasIn_link, hasInT_link, formula15, putBy_link, putByT_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, consOrd, formula12, hasIn_link, hasInT_link, formula15, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s5/cut-input/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula6_fold, formula18_fold, formula4_fold, formula8_fold, formula9_fold, formula21_fold, formula7_fold, formula10_fold, formula24_fold, formula11_fold, formula0_fold_nested, formula3_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, consOrd, formula12, hasIn_link, hasInT_link, formula15, putBy_link, putByT_link, slotLit]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, consOrd, formula12, hasIn_link, hasInT_link, formula15, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag, consOrd, formula12, hasIn_link, hasInT_link, formula15, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)

  all_goals
    erw [hasIn_link lib used _ gul tr]
    simp_all [flag] <;> rfl
  )

end Gen.TrimWorker
end Link
end Formalization
