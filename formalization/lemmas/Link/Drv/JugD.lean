import lemmas.Link.State.Jug

/-!
# The jug arms of the driver: twins for the fold links (track DRV, run one)

`+uni-ju` (Hoon 1071) is `?:  =(~ b)  a`, else `rep:by` over `b` with the gate
`|=([[p q] a] (~(put by a) p (~(uni in (~(get ju a) p)) q)))`.  Track ST's model `Jug.uniJu` is that fold on the
pairs of `Treap.rap b`.  Here, at the jugs keyed and filled by nouns (`pend.jets.long-ska`, `core.jets.long-ska`
of the `%fast` branch of `+poke`: `Jug.jugOf`):

* `uniJuStep p q a`: the gate.
* `uniJu_fold`: `Jug.uniJu a b` is the monadic fold of the gate over `Treap.rap b` (the form the link of
  `rep:by`, `repByT_l2`, reads).
* `jugNoun_zero`: a jug whose noun is `~` has no pairs (the test `=(~ b)`).
-/

set_option autoImplicit false

namespace Formalization.Link

open Nock Formalization.Hoon Formalization.Compiler Formalization.SkaModel Formalization.SkaModel.Ana
open Formalization.SkaModel.Jug

/-- A jug keyed and filled by nouns. -/
abbrev JugN := FinMap Noun (FinMap Noun Unit)

/-- **The gate of `+uni-ju`** (Hoon 1077, 1078). -/
noncomputable def uniJuStep (p : Noun) (q : FinMap Noun Unit) (a : JugN) : JugN :=
  Treap.put a p (uniIn (getJu a p) q)

/-- **`Jug.uniJu` is the fold of the gate** over the pairs of `b`. -/
theorem uniJu_fold (a b : JugN) :
    (Treap.rap b).foldlM (fun s p => some (uniJuStep p.1 p.2 s)) a = some (uniJu a b) := by
  unfold uniJu
  generalize Treap.rap b = L
  induction L generalizing a with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldlM_cons, List.foldl_cons]
    exact ih (uniJuStep x.1 x.2 a)

/-- **A jug whose noun is `~` has no pairs.** -/
theorem jugNoun_zero (b : JugN) (h : jugNoun b = A 0) : Treap.rap b = [] := by
  have hp := FinMap.preorder_toNoun FinMap.setNoun b
  rw [show b.toNoun FinMap.setNoun = A 0 from h] at hp
  have e : (b.rap.map fun e => C (TKey.enc e.1) (FinMap.setNoun e.2)) = [] := by
    rw [← hp]
    rfl
  exact List.map_eq_nil_iff.mp e

/-- `+uni-ju` at an empty second jug. -/
theorem uniJu_zero (a b : JugN) (h : jugNoun b = A 0) : uniJu a b = a := by
  unfold uniJu
  rw [jugNoun_zero b h]
  rfl

end Formalization.Link

#print axioms Formalization.Link.uniJu_fold
#print axioms Formalization.Link.jugNoun_zero
#print axioms Formalization.Link.uniJu_zero
