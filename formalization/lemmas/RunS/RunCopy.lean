import lemmas.RunS.RunLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Small facts for `+copy` (track RN1, 2026-12-10, cut 2026-12-15)

`put_put`, `copyNeed_none` (`+copy-need-make-ops` against `[%none ~]`), `mem_foldl_put`, `beq_false_of_ne`.  The
laws of `+copy` at one fork entry and of `+past-fork` that stood here were about the tree of forks and bonds; the
lazy need is flat since `005da1b5` and the case `[%6 p q r]` uses the law of `+copy` (`RunCopyLaw.lean`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

theorem put_put (m : TM Blob) (k : Nat) (a b : Blob) :
    HoonMap.put (HoonMap.put m k a) k b = HoonMap.put m k b := by
  apply TreapMap.ext
  intro x
  have e : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  rw [e, e]
  simp only [HoonMap.get_put]
  split <;> rfl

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

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := beq_eq_false_iff_ne.2 h

end Formalization.SkaModel.RunSpec
