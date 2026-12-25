import proofs.Sound.Run.RunLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Small facts for `+copy`

`copyNeed_none` (`+copy-need-make-ops` against `[%none ~]`), `mem_foldl_put`, `beq_false_of_ne`.  The
case `[%6 p q r]` uses the law of `+copy` (`RunCopyLaw.lean`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

theorem copyNeed_none (n : Need) (ops : List Pole) (g : Comp.Gen TM) :
    copyNeed n Need.none ops g = some ((n, ops), g) := by
  cases n <;> simp [copyNeed, pure, StateT.pure]

theorem mem_foldl_put (k : Nat) : ∀ (l : List Nat) (acc : LS),
    k ∈ HoonSet.toList (l.foldl HoonSet.put acc) ↔ k ∈ l ∨ k ∈ HoonSet.toList acc
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, mem_foldl_put k l, HoonSet.mem_put]
    simp only [List.mem_cons]
    constructor
    · intro h
      rcases h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro h
      rcases h with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

end Formalization.SkaModel.RunSpec
