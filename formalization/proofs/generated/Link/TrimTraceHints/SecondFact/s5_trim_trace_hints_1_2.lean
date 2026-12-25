import proofs.generated.Link.TrimTraceHints.SecondFact.Common

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^1/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/trim-trace-hints/$/^1/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_keybunt_context : Knowledge := Knowledge.slotP store [true, true] «s5/trim-trace-hints/$/^1/$/^2/$».row.k

theorem trim_trace_hints_keybunt_formula : store.env «s5/trim-trace-hints/$/^1/$/^2/$».row.f = formula13 := bell13_formula

theorem trim_trace_hints_keybunt_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^2/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^2/$».nomm := trim_trace_hints_keybunt_formula ▸ «s5/trim-trace-hints/$/^1/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `keybunt` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`k` any nouns that are their encodings, where the model `keyBuntT` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^1/$/^2».link (lib : Lib) {ctx : Noun} (k : Opt.TKey) :
    ∀ (x_k : Noun),
      fits store trim_trace_hints_keybunt_context ctx →
      x_k = (tkeyNoun (Opt.TKey.konst (A 0) (A 0))) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C x_k ctx)) formula13
        = some (Tone.zero (tkeyNoun (keyBuntT))) := by
  link_no_info (
  intro x_k hctx hx_k gul tr; subst hx_k; unfold keyBuntT
  all_goals (try rw [trim_trace_hints_keybunt_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^1/$/^2/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, keyBuntT])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^1/$/^2/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, keyBuntT] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, keyBuntT]) <;> try link_simp [«s5/trim-trace-hints/$/^1/$/^2/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, keyBuntT]) | link_context | link_split_if | (link_stuck [tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, keyBuntT])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, keyBuntT]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization
