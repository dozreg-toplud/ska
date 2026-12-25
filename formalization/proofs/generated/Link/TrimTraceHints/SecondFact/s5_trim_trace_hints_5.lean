import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_5_0

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^5/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.TrimTraceHints
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/trim-trace-hints/$/^5/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_blob1_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^5/$».row.k

theorem trim_trace_hints_blob1_formula : store.env «s5/trim-trace-hints/$/^5/$».row.f = formula6 := bell6_formula

theorem trim_trace_hints_blob1_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^5/$».row.k x) :
    minkR lib gul t x formula6 = nommG lib gul t x «s5/trim-trace-hints/$/^5/$».nomm := trim_trace_hints_blob1_formula ▸ «s5/trim-trace-hints/$/^5/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `blob1` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`b opened uns` any nouns that are their encodings, where the model `trimBlobT` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^5».link (lib : Lib) {ctx snes dk dc sopn suns tb ts tg sgs : Noun} (b : Blob) (opened uns : KSet) (hl2 : slot? 131071 ctx = some Pill.layer2) (hdc : slot? 1048575 dc = some Pill.layer2) (hk_dk : fits store (Knowledge.slotP store [true, true, true, false, true, false] «s5/trim-trace-hints/$/^5/$».row.k) dk) (hk_dc : fits store (Knowledge.slotP store [true, true, true, false, true, true, true, true] «s5/trim-trace-hints/$/^5/$».row.k) dc) (hk_tb : fits store (Knowledge.slotP store [true, true, true, true, true, true, false, false] «s5/trim-trace-hints/$/^5/$».row.k) tb) (hk_ts : fits store (Knowledge.slotP store [true, true, true, true, true, true, false, true, false] «s5/trim-trace-hints/$/^5/$».row.k) ts) (hk_tg : fits store (Knowledge.slotP store [true, true, true, true, true, true, false, true, true] «s5/trim-trace-hints/$/^5/$».row.k) tg) :
    ∀ (x_b x_opened x_uns : Noun),
      fits store trim_trace_hints_blob1_context ctx →
      x_b = b.toNoun → x_opened = (Ana.Treap.setNoun opened) → x_uns = (Ana.Treap.setNoun uns) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula6 (C x_b (C snes (C (C formula2 (C dk (C x_opened (C x_uns dc)))) (C sopn (C suns (C (C tb (C ts tg)) (C formula16 (C sgs ctx))))))))) formula6
        = some (Tone.zero (trimBlobT uns opened b).toNoun) := by
  link_no_info (
  intro x_b x_opened x_uns hctx hx_b hx_opened hx_uns gul tr; subst hx_b hx_opened hx_uns; unfold trimBlobT
  all_goals (
    obtain ⟨par, body, fin⟩ := b)
  all_goals (try rw [trim_trace_hints_blob1_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^5/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, blob_open, formula22, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^5/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, blob_open, formula22, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (skip_link lib) (first | first | rfl | assumption | intro x hx gul tr; exact h_gate x hx _ _ gul tr | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (skip_link lib Pole.toNoun (dropOpT uns opened)) (first | rfl | (intro x hx gul tr; exact «s5/trim-trace-hints/$/^5/$/^0».link lib x opened uns hl2 hdc (by first | assumption | prove_fits! | prove_fits) (by first | assumption | prove_fits! | prove_fits) (by first | assumption | prove_fits! | prove_fits) (by first | assumption | prove_fits! | prove_fits) (by first | assumption | prove_fits! | prove_fits) _ _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits) rfl rfl rfl gul tr))) | (link_peek <;> (try link_norm [blob_open, formula22, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^5/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, blob_open, formula22, slotLit]) | link_context | link_split_if | (link_stuck [blob_open, formula22, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [blob_open, formula22, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
