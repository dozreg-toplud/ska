import proofs.Sound.Analysis.PassFreeze

/-!
# Lemmas on infinite sequences: the pigeon hole, and subsequences

`pigeon_inf`, `subseq_of_inf`, `strictMono_le`: what the argument that the stack of functions in progress is finite uses
beside the tree theorem (`KruskalBT` of `PassFreeze.lean`): the formulas along a path of pushes are among finitely many,
so an infinite path has infinitely many frames of one formula.
-/

namespace Formalization
namespace SkaModel
namespace Ana

/-! ## No infinite path, from Kruskal -/

/-- **Pigeonhole for an infinite sequence in a finite list**: some value is
taken infinitely often. -/
theorem pigeon_inf {β : Type _} : ∀ (Fs : List β) (g : Nat → β), (∀ n, g n ∈ Fs) →
    ∃ a, ∀ N, ∃ n, N ≤ n ∧ g n = a
  | [], g, h => absurd (h 0) (by simp)
  | a :: Fs, g, h => by
    by_cases ha : ∀ N, ∃ n, N ≤ n ∧ g n = a
    · exact ⟨a, ha⟩
    · have : ∃ N0, ∀ n, N0 ≤ n → g n ≠ a := by
        refine Classical.byContradiction fun hn => ha fun N => ?_
        exact Classical.byContradiction fun hm => hn ⟨N, fun n hn' e => hm ⟨n, hn', e⟩⟩
      obtain ⟨N0, hN0⟩ := this
      obtain ⟨b, hb⟩ := pigeon_inf Fs (fun n => g (N0 + n)) (fun n => by
        rcases List.mem_cons.mp (h (N0 + n)) with e | e
        · exact absurd e (hN0 _ (Nat.le_add_right _ _))
        · exact e)
      refine ⟨b, fun N => ?_⟩
      obtain ⟨n, hn, e⟩ := hb N
      exact ⟨N0 + n, by omega, e⟩

/-- An increasing sequence of indices at which `g` takes the value `a`. -/
theorem subseq_of_inf {β : Type _} {g : Nat → β} {a : β} (h : ∀ N, ∃ n, N ≤ n ∧ g n = a) :
    ∃ s : Nat → Nat, (∀ n, s n < s (n + 1)) ∧ ∀ n, g (s n) = a := by
  let nx : Nat → Nat := fun m => Classical.choose (h (m + 1))
  have hnx : ∀ m, m + 1 ≤ nx m ∧ g (nx m) = a := fun m => Classical.choose_spec (h (m + 1))
  let s : Nat → Nat := fun n => Nat.rec (Classical.choose (h 0)) (fun _ m => nx m) n
  refine ⟨s, fun n => ?_, fun n => ?_⟩
  · show s n < nx (s n); have := (hnx (s n)).1; omega
  · cases n with
    | zero => exact (Classical.choose_spec (h 0)).2
    | succ n => exact (hnx (s n)).2

theorem strictMono_le {s : Nat → Nat} (hs : ∀ n, s n < s (n + 1)) : ∀ {i j : Nat}, i < j → s i < s j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · exact Nat.lt_trans (ih h) (hs j)
    · exact hs i

end Ana
end SkaModel
end Formalization
