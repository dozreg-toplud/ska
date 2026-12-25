import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s7_pole
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_2_0

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_opnb_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s5/trim-trace-hints/$/^2/$».row.k

theorem trim_trace_hints_opnb_formula : store.env «s5/trim-trace-hints/$/^2/$».row.f = formula4 := bell4_formula

theorem trim_trace_hints_opnb_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^2/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s5/trim-trace-hints/$/^2/$».nomm := trim_trace_hints_opnb_formula ▸ «s5/trim-trace-hints/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `opnb` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`b acc` any nouns that are their encodings, where the model `openedBlkT` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^2».link (lib : Lib) {ctx sk suns tb ts tg sgs : Noun} (b : Blob) (acc : KSet) (hl2 : slot? 131071 ctx = some Pill.layer2) (hk_tb : fits store (Knowledge.slotP store [true, true, true, false, false] «s5/trim-trace-hints/$/^2/$».row.k) tb) (hk_ts : fits store (Knowledge.slotP store [true, true, true, false, true, false] «s5/trim-trace-hints/$/^2/$».row.k) ts) (hk_tg : fits store (Knowledge.slotP store [true, true, true, false, true, true] «s5/trim-trace-hints/$/^2/$».row.k) tg) :
    ∀ (x_b x_acc : Noun),
      fits store trim_trace_hints_opnb_context ctx →
      x_b = b.toNoun → x_acc = (Ana.Treap.setNoun acc) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (C (C sk x_b) x_acc) (C suns (C (C tb (C ts tg)) (C formula16 (C sgs ctx)))))) formula4
        = some (Tone.zero (Ana.Treap.setNoun (openedBlkT b acc))) := by
  link_no_info (
  intro x_b x_acc hctx hx_b hx_acc gul tr; subst hx_b hx_acc; unfold openedBlkT
  all_goals (
    obtain ⟨par, body, fin⟩ := b
    (try (
      have h_pole : ∀ (sam : Noun) (hs : sam = C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0))))) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C sam ctx)) formula1
              = some (Tone.zero (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) :=
          fun sam hs gul tr => «s7/pole».link lib (ctx := ctx) (by prove_fits!) sam hs  gul tr
      skip)))
  all_goals (try rw [trim_trace_hints_opnb_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^2/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, blob_open, formula21, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^2/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, blob_open, formula21, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s7/pole».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (roll_link lib (pn := Pole.toNoun) (toN := Ana.Treap.setNoun) (gf := fun (op : Pole) (a : KSet) => some (openedOpT op a)) (I := fun _ => True) (hr := openedBlk_roll body acc)) (first | rfl | trivial | (intro _ _ _ _ _; trivial) | (intro p hp s s1 hs h gul tr; cases h; exact «s5/trim-trace-hints/$/^2/$/^0».link lib p s hl2 (by first | assumption | prove_fits! | prove_fits) (by first | assumption | prove_fits! | prove_fits) (by first | assumption | prove_fits! | prove_fits) _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits) rfl rfl gul tr))) | (link_peek <;> (try link_norm [blob_open, formula21, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^2/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, blob_open, formula21, slotLit]) | link_context | link_split_if | (link_stuck [blob_open, formula21, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [blob_open, formula21, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
