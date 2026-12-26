import proofs.Sound.Analysis.PassStab
import proofs.Sound.Analysis.ConvPass

/-!
# The member loop without a change, and the statement of the tree theorem

* `memberLoop_clean`: a member loop that reports no change leaves the members as they were.
* `BT`, `BTEmb`, `KruskalBT`: binary trees with labels, their embedding, and the statement of the tree theorem that
  the bound on the identities of a poke rests on.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## 1. A pass that goes on had a dirty member -/

/-- **A member loop over clean members runs nothing.** -/
theorem memberLoop_clean (env : Env R) (memoF : Memo M) :
    ∀ n index pass (ms : List Ident) (st : SkaState M R) r st',
      (∀ m ∈ ms, dirty m st = false) → memberLoop env memoF n index pass ms st = some (r, st') →
      r = (index, false) ∧ st' = st
  | 0 => by
    intro index pass ms st r st' _ h
    rw [memberLoop_zero] at h; cases h
  | n + 1 => by
    intro index pass ms st r st' hc h
    rw [memberLoop_succ] at h
    cases ms with
    | nil =>
      simp only [memberStep, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    | cons m ms =>
      simp only [memberStep, hc m List.mem_cons_self, ite_true] at h
      exact memberLoop_clean env memoF n index pass ms st r st' (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h

/-! ## 5. What (i) rests on

The argument uses that along one chain, the members of all its
passes lie in one finite list.  The argument of `AnaEnds.lean` for (i) is
Kruskal's theorem for the embedding `+he-sock` (a sock embeds in another when
it is a part of it, or the two are cells whose halves embed, a leaf only in an
equal leaf) over finitely many leaves.  It can be stated in Lean core, as
below (`KruskalBT`), with no Mathlib; `Ana.kruskalBT` (`KruskalBT.lean`) proves it.  It does
not give that finite list: past `he-threshold` frames of one formula the subjects
along one stack form a bad sequence, so no stack is infinite (one descent).
The finite list is about the union of the stacks of infinitely many passes,
and needs besides that the identities a run can push be finitely many at each
frame (finite branching, then König's lemma), which `HeBound.lean` does not
give either: it bounds the `%he` turns of one `resolve`. -/

/-- Binary trees with leaves in `L` (the shape of a sock: a leaf `|`, or `&`
over a noun). -/
inductive BT (L : Type) where
  | leaf : L → BT L
  | node : BT L → BT L → BT L

/-- The homeomorphic embedding of `+he-sock`: a part of the bigger tree, or
cells whose halves embed, or equal leaves. -/
inductive BTEmb {L : Type} : BT L → BT L → Prop where
  | leaf (a : L) : BTEmb (.leaf a) (.leaf a)
  | left {s t₁ t₂ : BT L} : BTEmb s t₁ → BTEmb s (.node t₁ t₂)
  | right {s t₁ t₂ : BT L} : BTEmb s t₂ → BTEmb s (.node t₁ t₂)
  | node {s₁ s₂ t₁ t₂ : BT L} : BTEmb s₁ t₁ → BTEmb s₂ t₂ → BTEmb (.node s₁ s₂) (.node t₁ t₂)

/-- **Kruskal's theorem for binary trees over finitely many leaves** (the
statement; the proof is `Ana.kruskalBT`, `KruskalBT.lean`): every infinite sequence has an earlier tree that embeds in a
later one. -/
def KruskalBT : Prop :=
  ∀ (L : Type) (ls : List L), (∀ a : L, a ∈ ls) → ∀ t : Nat → BT L, ∃ i j, i < j ∧ BTEmb (t i) (t j)

end Ana
end SkaModel
end Formalization
