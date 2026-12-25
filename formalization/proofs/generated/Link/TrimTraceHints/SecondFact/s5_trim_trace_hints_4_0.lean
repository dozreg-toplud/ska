import proofs.generated.Link.TrimTraceHints.SecondFact.Common
import proofs.generated.Link.TrimTraceHints.SecondFact.s5_trim_trace_hints_3

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^4/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^4/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_frames_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^4/$/^0/$».row.k

theorem trim_trace_hints_frames_formula : store.env «s5/trim-trace-hints/$/^4/$/^0/$».row.f = formula7 := bell7_formula

theorem trim_trace_hints_frames_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^4/$/^0/$».row.k x) :
    minkR lib gul t x formula7 = nommG lib gul t x «s5/trim-trace-hints/$/^4/$/^0/$».nomm := trim_trace_hints_frames_formula ▸ «s5/trim-trace-hints/$/^4/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `frames` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`g body opened uns` any nouns that are their encodings, where the model `framesC` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^4/$/^0».link (lib : Lib) {ctx sb stop sstk dk dc sopn suns tb ts tg sgs : Noun} (g : List (Option Opt.TKey)) (body : List Pole) (opened uns : KSet) (hl2 : slot? 131071 ctx = some Pill.layer2) (hdc : slot? 1048575 dc = some Pill.layer2) (hk_dk : fits store (Knowledge.slotP store [true, true, true, true, true, true, false, true, false] «s5/trim-trace-hints/$/^4/$/^0/$».row.k) dk) (hk_dc : fits store (Knowledge.slotP store [true, true, true, true, true, true, false, true, true, true, true] «s5/trim-trace-hints/$/^4/$/^0/$».row.k) dc) (hk_tb : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, false, false] «s5/trim-trace-hints/$/^4/$/^0/$».row.k) tb) (hk_ts : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, false, true, false] «s5/trim-trace-hints/$/^4/$/^0/$».row.k) ts) (hk_tg : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, false, true, true] «s5/trim-trace-hints/$/^4/$/^0/$».row.k) tg) :
    ∀ (x_g x_body x_opened x_uns : Noun),
      fits store trim_trace_hints_frames_context ctx →
      x_g = (listNoun (unitNoun tkeyNoun) g) → x_body = (listNoun Pole.toNoun body) → x_opened = (Ana.Treap.setNoun opened) → x_uns = (Ana.Treap.setNoun uns) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C x_g x_body) (C sb (C stop (C formula9 (C sstk (C (C formula2 (C dk (C x_opened (C x_uns dc)))) (C sopn (C suns (C (C tb (C ts tg)) (C formula16 (C sgs ctx)))))))))))) formula7
        = some (Tone.zero (unitNoun (listNoun (unitNoun tkeyNoun)) (framesC uns opened body g))) := by
  link_no_info (
  fun_induction framesC uns opened body g <;> intro x_g x_body x_opened x_uns hctx hx_g hx_body hx_opened hx_uns gul tr <;> subst hx_g hx_body hx_opened hx_uns
  all_goals (try rw [trim_trace_hints_frames_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^4/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, ↓traceR_fold, traceR_val, ↓noKeyR_fold, noKeyR_val, traceNoun_mk, frameNoun_mk, ukey_inj, ukey_eq_some, ukey_eq_none, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^4/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, ↓traceR_fold, traceR_val, ↓noKeyR_fold, noKeyR_val, traceNoun_mk, frameNoun_mk, ukey_inj, ukey_eq_some, ukey_eq_none, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s5/trim-trace-hints/$/^3».link lib) (first | assumption | prove_fits | rfl | (simp [tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, ↓traceR_fold, traceR_val, ↓noKeyR_fold, noKeyR_val, traceNoun_mk, frameNoun_mk, ukey_inj, ukey_eq_some, ukey_eq_none, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^4/$/^0/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, ↓traceR_fold, traceR_val, ↓noKeyR_fold, noKeyR_val, traceNoun_mk, frameNoun_mk, ukey_inj, ukey_eq_some, ukey_eq_none, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, ↓traceR_fold, traceR_val, ↓noKeyR_fold, noKeyR_val, traceNoun_mk, frameNoun_mk, ukey_inj, ukey_eq_some, ukey_eq_none, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, ↓traceR_fold, traceR_val, ↓noKeyR_fold, noKeyR_val, traceNoun_mk, frameNoun_mk, ukey_inj, ukey_eq_some, ukey_eq_none, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
