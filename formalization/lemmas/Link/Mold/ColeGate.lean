import lemmas.Link.Mold.Cole

/-!
# The test `=(~ cands)` of `+cole-match` (helper k11)

The gate of `+cole-match` (Hoon 1302) tests `?:  =(~ cands)  ~` on the set `(~(get ju arms) fol.b)`.  The Nock's
`=` gives `A 0 = setNoun s`, and the split of that test leaves the hypothesis in that orientation: `simp [*]` then
rewrites every `A 0` of the goal into the set.  Read the other way round, as the model `coleMatchN` writes it
(`setNoun s = A 0`), the hypothesis rewrites the set into `A 0`, which is what the run needs.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana

/-- The test `A 0 = setNoun s` the other way round. -/
theorem setNoun_a0_flip {M : Type → Type → Type} [Treap M] {κ : Type} [TKey κ] (s : M κ Unit) :
    (A 0 = Treap.setNoun s) = (Treap.setNoun s = A 0) :=
  propext eq_comm

#print axioms setNoun_a0_flip

end Link
end Formalization
