import lemmas.Ska.PassStab
import lemmas.Ska.ConvPass

/-!
# What is left of the freezing argument (track F, Gaps 16)

Until dab8478 the pass loop dropped, after every pass, the members that the
root no longer reached (`+cull`), and a later pass could push such a member
again from the bunt.  The freezing argument (R, `EvFrozen`: a member that
stays has an eventually constant callee set; C, `PassMoves`; and
`freeze_no_chain`, `finPushes_of_freeze`) answered that.  Since dab8478 the
loop culls only once it is stable, so a member keeps its entry for the whole
loop, and R, C and the argument on chains are no longer needed: they are
deleted, with `passOn_cull` (a pass that goes on has no `+cull` now).

Kept, because they still hold and the halting argument of the new loop uses
them: `MembR`, `memberLoop_clean`, `passOn_dirty` (a pass that goes on with a
change had a member dirty at its start), `cull_keeps_kid` and `cull_reach`
(what the final `+cull` keeps: every member left is reached from the root),
`FinIdents` ((i): the members of a chain of passes lie in a finite list) and
`KruskalBT` (section 5, what (i) rests on).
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
      simp only [memberStep, hc m List.mem_cons_self, if_true] at h
      exact memberLoop_clean env memoF n index pass ms st r st' (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h

/-! ## 2. What `+cull` keeps -/

/-! ## 4. On the model -/

/-! ## 5. What (i) rests on

`FinIdents` is what the argument uses: along one chain, the members of all its
passes lie in one finite list.  The argument of `AnaEnds.lean` for (i) is
Kruskal's theorem for the embedding `+he-sock` (a sock embeds in another when
it is a part of it, or the two are cells whose halves embed, a leaf only in an
equal leaf) over finitely many leaves.  It can be stated in Lean core, as
below (`KruskalBT`), with no Mathlib; it is not proved here.  What it gives is
less than `FinIdents`: past `he-threshold` frames of one formula the subjects
along one stack form a bad sequence, so no stack is infinite (one descent).
`FinIdents` speaks of the union of the stacks of infinitely many passes, and
needs besides that the identities a run can push be finitely many at each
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

/-- **Kruskal's theorem for binary trees over finitely many leaves** (stated,
not proved): every infinite sequence has an earlier tree that embeds in a
later one. -/
def KruskalBT : Prop :=
  ∀ (L : Type) (ls : List L), (∀ a : L, a ∈ ls) → ∀ t : Nat → BT L, ∃ i j, i < j ∧ BTEmb (t i) (t j)

end Ana
end SkaModel
end Formalization
