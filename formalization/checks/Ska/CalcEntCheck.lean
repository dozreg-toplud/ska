import lemmas.Ska.RawInvCLKUStack

/-!
# The top predicate and the pending mark: the laws are met by a marked family (track CU1, CALC-ENT)

A family over the ghost `Bool` (the mark) that holds "the first element's ghost is unmarked" meets `GFam` at the
top predicate `Tp := some (· = false)`: `perm` is asked only to a stack with an unmarked head, `enter` and `reset`
pick the unmarked ghost, and `leave` gets the caller's ghost back unmarked through the frame law
`Fl := some fun γ0 _ => γ0 = false`.  With `Pm := some fun _ => true` the pending element of `+fork` and
`+fork-sure` is marked, so the clause is false at a stack that starts with it: such a family tells the pending
element from the element the run is at (the ask of DF1).
-/

namespace Formalization
namespace SkaModel
namespace Raw
namespace CalcEntCheck

open Nock Comp Lazy

variable {S : Type} [HoonSet S]

/-- The first element's ghost is unmarked. -/
def TopOff {σ : Type} (l : List (GEl S Bool)) (_ : σ) : Prop := ∀ g R γ l', l = (g, R, γ) :: l' → γ = false

theorem gFam_topOff {σ : Type} :
    GFam (S := S) (σ := σ) TopOff none (some fun γ0 _ => γ0 = false) (some (· = false)) where
  perm _ _ := ⟨fun h => h, fun t _ => t⟩
  swap _ h := fun _ _ _ _ e => by cases e; exact h _ _ _ _ rfl
  shelve _ h := fun _ _ _ _ e => by cases e; exact h _ _ _ _ rfl
  dup0 _ _ h := fun _ _ _ _ e => by cases e; exact h _ _ _ _ rfl
  enter _ h := ⟨false, h _ _ _ _ rfl, fun _ _ _ _ e => by cases e; rfl⟩
  leave _ h := fun _ _ _ _ e => by cases e; exact h.1
  reset _ _ := ⟨false, fun _ _ _ _ e => by cases e; rfl⟩

/-- The clause fails at a stack whose first element carries the mark. -/
example {σ : Type} (g : CGoalL S) (R : List (Lazy S)) (Gs : List (GEl S Bool)) (s : σ) :
    ¬ TopOff ((g, R, pmG (some fun _ => true) false) :: Gs) s := fun h => by
  have := h _ _ _ _ rfl
  cases this

#check @gFam_topOff
#print axioms gFam_topOff

end CalcEntCheck
end Raw
end SkaModel
end Formalization
