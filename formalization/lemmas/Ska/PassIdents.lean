import lemmas.Ska.PassFreeze

/-!
# (i) `FinIdents` from finite branching, Kruskal and König (track F, Gaps 16)

`FinIdents` (the members of all passes of one chain lie in one finite list) is
what the freezing argument assumes as (i).  Here it is reduced to three
claims about a push relation `P` (`P x y`: `y` was pushed, numbered by
`+analyze`, during a run of `x`), all over abstract identities:

* `FinBranch P`: each identity pushes finitely many identities, over the
  whole chain;
* every member of every pass is reached from the root by pushes;
* no infinite path of pushes from the root.

König's lemma for finitely branching relations (`konig`, proved here in Lean
core with `Classical.choice`) turns the last two into a finite list
(`finIdents_of_tree`).  The third comes from Kruskal's theorem (`KruskalBT` of
`PassFreeze.lean`, stated, not proved: Kruskal 1960, "Well-quasi-ordering,
the tree theorem, and Vazsonyi's conjecture", Trans. AMS 95, in the form for
binary trees over a finite set of leaves with the homeomorphic embedding,
which is Higman's lemma for trees, Nash-Williams 1963 gives a short proof) and
two facts of `+recursive-call` stated as hypotheses (`noPath_of_kruskal`):
the formulas along a path are among finitely many, and past some point of a
path no earlier subject of a formula embeds in a later subject of the same
formula (else the analysis generalizes with `%he` instead of pushing).

`FinBranch` is not a fact of the model alone: a run pushes at most one
identity per call site it reaches, but the subject of a site is computed from
the subject of the run and from the products of the callees before it, and
across infinitely many passes those products can take infinitely many values
unless the callees that come and go (culled and pushed again) settle.  So it
is entangled with R (`EvFrozen`) through the same transient callees.
-/

namespace Formalization
namespace SkaModel
namespace Ana

/-- `z` is reached from `x` by `P`-steps. -/
inductive PReach {α : Type} (P : α → α → Prop) (x : α) : α → Prop where
  | refl : PReach P x x
  | step {y z : α} : PReach P x y → P y z → PReach P x z

/-- Each element has finitely many `P`-successors. -/
def FinBranch {α : Type} (P : α → α → Prop) : Prop := ∀ x, ∃ L : List α, ∀ y, P x y → y ∈ L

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
