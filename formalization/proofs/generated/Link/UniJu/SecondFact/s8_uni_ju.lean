import proofs.generated.Link.UniJu.SecondFact.Common
import proofs.generated.Link.UniJu.SecondFact.s8_uni_ju_0

/-
Table `UniJu`, arm `s8/uni-ju/$/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.UniJu
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/uni-ju/$/$` knows of the context of its gate. -/
noncomputable abbrev uni_ju_inner_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s8/uni-ju/$/$».row.k

theorem uni_ju_inner_formula : store.env «s8/uni-ju/$/$».row.f = formula1 := bell1_formula

theorem uni_ju_inner_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/uni-ju/$/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s8/uni-ju/$/$».nomm := uni_ju_inner_formula ▸ «s8/uni-ju/$/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `inner` of `+uni-ju`** (generated), in the call form: on its subject with the variables
`b a` any nouns that are their encodings, where the model `SkaModel.Jug.uniJu` returns, the Nock of the pill returns its value. -/
theorem «s8/uni-ju/$».link (lib : Lib) {ctx ubat : Noun} (b : FinMap Noun (FinMap Noun Unit)) (a : FinMap Noun (FinMap Noun Unit)) (hl2 : slot? 8191 ctx = some Pill.layer2) (hk_ubat : fits store (Knowledge.slotP store [true, true, false] «s8/uni-ju/$/$».row.k) ubat) :
    ∀ (x_b x_a : Noun),
      fits store uni_ju_inner_context ctx →
      x_b = (Ana.Treap.toNoun Ana.Treap.setNoun b) → x_a = (Ana.Treap.toNoun Ana.Treap.setNoun a) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C x_b (C ubat (C x_a ctx)))) formula1
        = some (Tone.zero (Ana.Treap.toNoun Ana.Treap.setNoun (SkaModel.Jug.uniJu a b))) := by
  link_no_info (
  intro x_b x_a hctx hx_b hx_a gul tr; subst hx_b hx_a; unfold SkaModel.Jug.uniJu
  all_goals (
    have hr := uniJu_fold a b; unfold SkaModel.Jug.uniJu at hr
    rcases treapNoun_cases Ana.Treap.setNoun b with hb | ⟨np, nq, nl, nr, hn⟩
    all_goals first | (have hz := jugNoun_zero b hb; rw [hb]; simp only [hz, List.foldl_nil]) | (have hn' : KeptFact (C (C np nq) (C nl nr) = Ana.Treap.toNoun Ana.Treap.setNoun b) := hn.symm; rw [hn]; clear hn))
  all_goals (try rw [uni_ju_inner_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/uni-ju/$/$».nomm, formula0_fold, formula1_fold, formula5, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/uni-ju/$/$».nomm, formula0_fold, formula1_fold, formula5, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (repByT_link lib (f := Ana.Treap.setNoun) (toN := fun s : FinMap Noun (FinMap Noun Unit) => (Ana.Treap.toNoun Ana.Treap.setNoun s)) (gf := fun (p : Noun × FinMap Noun Unit) (s : FinMap Noun (FinMap Noun Unit)) => some (uniJuStep (p.1) (p.2) s)) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s' hi h gul tr; injection h with h; subst h; exact «s8/uni-ju/$/$/^0».link lib (p.1) (p.2) (s) hl2 (by prove_fits!) _ _ _ (by prove_fits_door) rfl rfl rfl gul tr) | (simp [listNoun, flag, HoonSet.toNoun_empty]; done))) | (link_peek <;> (try link_norm [formula5, slotLit]) <;> try link_simp [«s8/uni-ju/$/$».nomm, formula0_fold, formula1_fold, formula5, slotLit]) | link_context | link_split_if | (link_stuck [formula5, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [formula5, slotLit]))
  all_goals (try grind)
  )

end Gen.UniJu
end Link
end Formalization
