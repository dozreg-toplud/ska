import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveEmptyMiddle
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev rewrite_hop_pass_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row.k

theorem rewrite_hop_pass_formula : store.env «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row.f = formula4 := bell4_formula

theorem rewrite_hop_pass_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm := rewrite_hop_pass_formula ▸ «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `pass` of `+rewrite-hop`** (generated), in the call form: on its subject with the variables
`a sub` any nouns that are their encodings, where the model `passArgT` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2».link (lib : Lib) {ctx snex sj : Noun} (sub : TreapMap Hoon.mugF (Option Nat)) (a : Option Nat) (hl2 : slot? 2097151 ctx = some Pill.layer2) :
    ∀ (x_a x_sub : Noun),
      fits store rewrite_hop_pass_context ctx →
      x_a = (unitNoun A a) → x_sub = (HoonMap.toNoun (unitNoun A) sub) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C x_a (C x_sub (C snex (C formula5 (C sj ctx)))))) formula4
        = some (Tone.zero (unitNoun A (passArgT sub a))) := by
  link_no_info (
  intro x_a x_sub hctx hx_a hx_sub gul tr; subst hx_a hx_sub; unfold passArgT
  all_goals (try rw [rewrite_hop_pass_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, unitNoun_link_none, unitNoun_link_some, passArg_noun, formula20, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, unitNoun_link_none, unitNoun_link_some, passArg_noun, formula20, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [unitNoun_link_none, unitNoun_link_some, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [unitNoun_link_none, unitNoun_link_some, passArg_noun, formula20, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, unitNoun_link_none, unitNoun_link_some, passArg_noun, formula20, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) | link_context | link_split_if | (link_stuck [unitNoun_link_none, unitNoun_link_some, passArg_noun, formula20, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [unitNoun_link_none, unitNoun_link_some, passArg_noun, formula20, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization
