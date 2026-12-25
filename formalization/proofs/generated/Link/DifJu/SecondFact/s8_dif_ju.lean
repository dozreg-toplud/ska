import proofs.generated.Link.DifJu.SecondFact.Common
import proofs.generated.Link.DifJu.SecondFact.s8_dif_ju_0

/-
Table `DifJu`, arm `s8/dif-ju/$/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.DifJu
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/dif-ju/$/$` knows of the context of its gate. -/
noncomputable abbrev dif_ju_inner_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s8/dif-ju/$/$».row.k

theorem dif_ju_inner_formula : store.env «s8/dif-ju/$/$».row.f = formula1 := bell1_formula

theorem dif_ju_inner_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/dif-ju/$/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s8/dif-ju/$/$».nomm := dif_ju_inner_formula ▸ «s8/dif-ju/$/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `inner` of `+dif-ju`** (generated), in the call form: on its subject with the variables
`b a` any nouns that are their encodings, where the model `SkaModel.Jug.difJu` returns, the Nock of the pill returns its value. -/
theorem «s8/dif-ju/$».link (lib : Lib) {ctx abat : Noun} (b : FinMap Noun (FinMap Noun Unit)) (a : FinMap Noun (FinMap Noun Unit)) (hl2 : slot? 8191 ctx = some Pill.layer2) (hk_abat : fits store (Knowledge.slotP store [true, true, false] «s8/dif-ju/$/$».row.k) abat) :
    ∀ (x_b x_a : Noun),
      fits store dif_ju_inner_context ctx →
      x_b = (Ana.Treap.toNoun Ana.Treap.setNoun b) → x_a = (Ana.Treap.toNoun Ana.Treap.setNoun a) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C x_b (C abat (C x_a ctx)))) formula1
        = some (Tone.zero (Ana.Treap.toNoun Ana.Treap.setNoun (SkaModel.Jug.difJu a b))) := by
  link_no_info (
  intro x_b x_a hctx hx_b hx_a gul tr; subst hx_b hx_a; unfold SkaModel.Jug.difJu
  all_goals (
    have hr := difJu_fold a b; unfold SkaModel.Jug.difJu at hr
    have hi := fun gul tr => intByT_link lib Ana.Treap.setNoun Ana.Treap.setNoun b a gul tr
    have hd := fun gul tr => difByT_link lib Ana.Treap.setNoun Ana.Treap.setNoun a b gul tr
    rcases treapNoun_cases Ana.Treap.setNoun (intN b a) with hz | ⟨np, nq, nl, nr, hn⟩
    all_goals first | (have he := difJu_zero a b hz; unfold SkaModel.Jug.difJu at he; rw [he]; rw [hz] at hi; clear hr he) | (have hn' : KeptFact (C (C np nq) (C nl nr) = Ana.Treap.toNoun Ana.Treap.setNoun (intN b a)) := hn.symm; rw [hn] at hi; clear hn))
  all_goals (try rw [dif_ju_inner_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/dif-ju/$/$».nomm, formula0_fold, formula1_fold, formula7, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/dif-ju/$/$».nomm, formula0_fold, formula1_fold, formula7, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (repByT_link lib (f := Ana.Treap.setNoun) (toN := fun s : FinMap Noun (FinMap Noun Unit) => (Ana.Treap.toNoun Ana.Treap.setNoun s)) (gf := fun (p : Noun × FinMap Noun Unit) (s : FinMap Noun (FinMap Noun Unit)) => some (difJuStepN (p.1) (p.2) s b)) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s' hi h gul tr; injection h with h; subst h; exact «s8/dif-ju/$/$/^0».link lib (p.1) (p.2) (s) (b) hl2 (by prove_fits!) _ _ _ _ (by prove_fits_door) rfl rfl rfl rfl gul tr) | (simp [listNoun, flag, HoonSet.toNoun_empty]; done))) | link_library_formula | (link_peek <;> (try link_norm [formula7, slotLit]) <;> try link_simp [«s8/dif-ju/$/$».nomm, formula0_fold, formula1_fold, formula7, slotLit]) | link_context | link_split_if | (link_stuck [formula7, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [formula7, slotLit]))
  all_goals (try grind)
  )

end Gen.DifJu
end Link
end Formalization
