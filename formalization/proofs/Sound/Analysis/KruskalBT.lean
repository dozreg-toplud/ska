import proofs.Sound.Analysis.PassFreeze

/-!
# Kruskal's tree theorem for binary trees over finitely many leaves

`kruskalBT : KruskalBT` (the statement is in `PassFreeze.lean`, section 5):
every infinite sequence of binary trees with leaves in a finite type has an
earlier tree that embeds (`BTEmb`) in a later one.  Lean core only, no Mathlib.

The proof is Nash-Williams' minimal bad sequence.

1. `exists_minBad`: if a bad sequence exists (no earlier term embeds in a later
   one), there is a bad sequence `m` that is minimal: a bad sequence that
   agrees with `m` below `n` has a term at `n` at least as big as `m n`.
2. `children_good`: a sequence of immediate subtrees of the terms of `m` is
   not bad (else splice it into `m` at the least index it touches and
   contradict the minimality).
3. `exists_mono_sub`: hence the left subtrees have an infinite subsequence in
   which every earlier one embeds in every later one (`BTEmb` is transitive);
   along it two right subtrees embed (2 again), so two nodes of `m` embed.
4. The terms of `m` that are leaves: if they are infinitely many, two of them
   bear the same leaf (`pigeon`, the leaves lie in a finite list).
-/

namespace Formalization
namespace SkaModel
namespace Ana
namespace KruskalBTProof

variable {L : Type}

/-- The number of nodes. -/
def size : BT L → Nat
  | .leaf _ => 0
  | .node a b => size a + size b + 1

/-- The left subtree of a node (a leaf is left as it is). -/
def lft : BT L → BT L
  | .leaf x => .leaf x
  | .node a _ => a

/-- The right subtree of a node (a leaf is left as it is). -/
def rgt : BT L → BT L
  | .leaf x => .leaf x
  | .node _ b => b

/-- The embedding is transitive. -/
theorem emb_trans {a b c : BT L} (hab : BTEmb a b) (hbc : BTEmb b c) : BTEmb a c := by
  induction hbc generalizing a with
  | leaf x => exact hab
  | left _ ih => exact .left (ih hab)
  | right _ ih => exact .right (ih hab)
  | node h1 h2 ih1 ih2 =>
    cases hab with
    | left h => exact .left (ih1 h)
    | right h => exact .right (ih2 h)
    | node g1 g2 => exact .node (ih1 g1) (ih2 g2)

/-- An immediate subtree. -/
def Child (s t : BT L) : Prop := ∃ a b, t = .node a b ∧ (s = a ∨ s = b)

theorem Child.size_lt {s t : BT L} : Child s t → size s < size t := by
  rintro ⟨a, b, rfl, rfl | rfl⟩ <;> simp only [size] <;> omega

theorem Child.emb {x s t : BT L} : Child s t → BTEmb x s → BTEmb x t := by
  rintro ⟨a, b, rfl, rfl | rfl⟩ h
  · exact .left h
  · exact .right h

/-- A bad sequence: no earlier term embeds in a later one. -/
def Bad (f : Nat → BT L) : Prop := ∀ i j, i < j → ¬ BTEmb (f i) (f j)

/-! ## 1. Order theory: least rank, subsequences, the pigeonhole -/

/-- A nonempty predicate has a member of least rank. -/
theorem exists_min {α : Sort u} (P : α → Prop) (rk : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rk y ≤ rk z := by
  generalize hn : rk x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    by_cases h : ∀ z, P z → rk x ≤ rk z
    · exact ⟨x, hx, h⟩
    · have ⟨z, hz⟩ := Classical.not_forall.mp h
      have ⟨hz1, hz2⟩ := Classical.not_imp.mp hz
      exact ih (rk z) (by omega) z hz1 rfl

theorem strictMono_of_succ {φ : Nat → Nat} (h : ∀ k, φ k < φ (k + 1)) :
    ∀ i j, i < j → φ i < φ j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hi : i = j
    · subst hi; exact h i
    · exact Nat.lt_trans (ih (by omega)) (h j)

/-- `nxt` iterated from `a`. -/
def iter (nxt : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | k + 1 => nxt (iter nxt a k)

/-- A property that holds at arbitrarily late indices holds along a strictly
increasing sequence of indices. -/
theorem exists_sub_of_frequently (Q : Nat → Prop) (hQ : ∀ N, ∃ n, N ≤ n ∧ Q n) :
    ∃ ψ : Nat → Nat, (∀ i j, i < j → ψ i < ψ j) ∧ ∀ k, Q (ψ k) := by
  have ⟨nxt, hnxt⟩ : ∃ nxt : Nat → Nat, ∀ N, N ≤ nxt N ∧ Q (nxt N) :=
    ⟨fun N => Classical.choose (hQ N), fun N => Classical.choose_spec (hQ N)⟩
  refine ⟨iter (fun p => nxt (p + 1)) (nxt 0), strictMono_of_succ (fun k => ?_), fun k => ?_⟩
  · have := (hnxt (iter (fun p => nxt (p + 1)) (nxt 0) k + 1)).1
    simp only [iter]; omega
  · cases k with
    | zero => exact (hnxt 0).2
    | succ k => exact (hnxt _).2

/-- If every subsequence of `g` has an earlier term that embeds in a later one,
`g` has a subsequence in which every earlier term embeds in every later one. -/
theorem exists_mono_sub (g : Nat → BT L)
    (hgood : ∀ ψ : Nat → Nat, ∃ i j, i < j ∧ BTEmb (g (ψ i)) (g (ψ j))) :
    ∃ φ : Nat → Nat, (∀ i j, i < j → φ i < φ j) ∧
      ∀ i j, i < j → BTEmb (g (φ i)) (g (φ j)) := by
  -- an index is terminal when its term embeds in no later term
  by_cases hterm : ∀ N, ∃ n, N ≤ n ∧ ∀ j, n < j → ¬ BTEmb (g n) (g j)
  · -- infinitely many terminal indices: they are a bad subsequence
    obtain ⟨ψ, hψ, hT⟩ := exists_sub_of_frequently _ hterm
    obtain ⟨i, j, hij, he⟩ := hgood ψ
    exact absurd he (hT i _ (hψ i j hij))
  · -- past `N` every term embeds in a later one: follow the chain
    have ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ∃ j, n < j ∧ BTEmb (g n) (g j) := by
      apply Classical.byContradiction
      intro hc; apply hterm; intro N
      apply Classical.byContradiction
      intro hc2; apply hc; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction
      intro hc3; apply hc2
      exact ⟨n, hn, fun j hj he => hc3 ⟨j, hj, he⟩⟩
    have ⟨nxt, hnxt⟩ : ∃ nxt : Nat → Nat, ∀ n, N ≤ n → n < nxt n ∧ BTEmb (g n) (g (nxt n)) :=
      ⟨fun n => if h : N ≤ n then Classical.choose (hN n h) else n + 1, fun n h => by
        simp only [dite_eq_left h]; exact Classical.choose_spec (hN n h)⟩
    have hφN : ∀ k, N ≤ iter nxt N k := by
      intro k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => have := (hnxt _ ih).1; simp only [iter]; omega
    have hstep : ∀ k, iter nxt N k < iter nxt N (k + 1) := fun k => (hnxt _ (hφN k)).1
    refine ⟨iter nxt N, strictMono_of_succ hstep, ?_⟩
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hj : BTEmb (g (iter nxt N j)) (g (iter nxt N (j + 1))) := (hnxt _ (hφN j)).2
      by_cases hi : i = j
      · subst hi; exact hj
      · exact emb_trans (ih (by omega)) hj

/-- The pigeonhole: if at arbitrarily late indices `Q i a` holds for some `a`
of a finite list, it holds at arbitrarily late indices for one `a`. -/
theorem pigeon (ls : List L) (Q : Nat → L → Prop)
    (h : ∀ N, ∃ i, N ≤ i ∧ ∃ a, a ∈ ls ∧ Q i a) : ∃ a, ∀ N, ∃ i, N ≤ i ∧ Q i a := by
  induction ls with
  | nil => obtain ⟨_, _, a, ha, _⟩ := h 0; cases ha
  | cons a ls ih =>
    by_cases ha : ∀ N, ∃ i, N ≤ i ∧ Q i a
    · exact ⟨a, ha⟩
    · have ⟨N0, hN0⟩ := Classical.not_forall.mp ha
      apply ih
      intro N
      obtain ⟨i, hi, b, hb, hQ⟩ := h (N + N0)
      refine ⟨i, by omega, b, ?_, hQ⟩
      cases hb with
      | head => exact absurd ⟨i, by omega, hQ⟩ hN0
      | tail _ hb => exact hb

/-! ## 2. The minimal bad sequence -/

/-- `g` is bad and its term at `n` is the smallest among the bad sequences that
agree with it below `n`. -/
def MinAt (n : Nat) (g : Nat → BT L) : Prop :=
  Bad g ∧ ∀ h, Bad h → (∀ k, k < n → h k = g k) → size (g n) ≤ size (h n)

theorem exists_minAt (n : Nat) (f : Nat → BT L) (hf : Bad f) :
    ∃ g, (∀ k, k < n → g k = f k) ∧ MinAt n g := by
  have ⟨g, ⟨hg1, hg2⟩, hmin⟩ :=
    exists_min (fun h : Nat → BT L => Bad h ∧ ∀ k, k < n → h k = f k)
      (fun h => size (h n)) f ⟨hf, fun _ _ => rfl⟩
  exact ⟨g, hg2, hg1, fun h hh hk =>
    hmin h ⟨hh, fun k hkn => (hk k hkn).trans (hg2 k hkn)⟩⟩

/-- One step: keep the terms below `n`, make the term at `n` minimal. -/
noncomputable def step (n : Nat) (p : {g : Nat → BT L // Bad g}) : {g : Nat → BT L // Bad g} :=
  ⟨Classical.choose (exists_minAt n p.1 p.2),
    (Classical.choose_spec (exists_minAt n p.1 p.2)).2.1⟩

theorem step_agree (n : Nat) (p : {g : Nat → BT L // Bad g}) :
    ∀ k, k < n → (step n p).1 k = p.1 k :=
  (Classical.choose_spec (exists_minAt n p.1 p.2)).1

theorem step_min (n : Nat) (p : {g : Nat → BT L // Bad g}) : MinAt n (step n p).1 :=
  (Classical.choose_spec (exists_minAt n p.1 p.2)).2

/-- The approximations: `chain p n` is minimal at `n` and agrees with
`chain p (n - 1)` below `n`. -/
noncomputable def chain (p : {g : Nat → BT L // Bad g}) : Nat → {g : Nat → BT L // Bad g}
  | 0 => step 0 p
  | n + 1 => step (n + 1) (chain p n)

theorem chain_min (p : {g : Nat → BT L // Bad g}) (n : Nat) : MinAt n (chain p n).1 := by
  cases n with
  | zero => exact step_min 0 p
  | succ n => exact step_min (n + 1) (chain p n)

theorem chain_agree (p : {g : Nat → BT L // Bad g}) (k d : Nat) :
    (chain p (k + d)).1 k = (chain p k).1 k := by
  induction d with
  | zero => rfl
  | succ d ih => exact (step_agree (k + d + 1) (chain p (k + d)) k (by omega)).trans ih

theorem chain_eq (p : {g : Nat → BT L // Bad g}) {k n : Nat} (h : k ≤ n) :
    (chain p n).1 k = (chain p k).1 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact chain_agree p k d

/-- **The minimal bad sequence.** -/
theorem exists_minBad (f : Nat → BT L) (hf : Bad f) :
    ∃ m : Nat → BT L, Bad m ∧
      ∀ n h, Bad h → (∀ k, k < n → h k = m k) → size (m n) ≤ size (h n) := by
  refine ⟨fun n => (chain ⟨f, hf⟩ n).1 n, fun i j hij he => ?_, fun n h hh hk => ?_⟩
  · have he' : BTEmb ((chain ⟨f, hf⟩ i).1 i) ((chain ⟨f, hf⟩ j).1 j) := he
    rw [← chain_eq ⟨f, hf⟩ (Nat.le_of_lt hij)] at he'
    exact (chain ⟨f, hf⟩ j).2 i j hij he'
  · exact (chain_min ⟨f, hf⟩ n).2 h hh
      (fun k hkn => (hk k hkn).trans (chain_eq ⟨f, hf⟩ (Nat.le_of_lt hkn)).symm)

/-! ## 3. The immediate subtrees of a minimal bad sequence -/

/-- `m` below `n`, then `g` from `k0` on. -/
def splice (m g : Nat → BT L) (n k0 : Nat) : Nat → BT L :=
  fun i => if i < n then m i else g (k0 + (i - n))

/-- A sequence of immediate subtrees of the terms of a minimal bad sequence is
not bad. -/
theorem children_good (m : Nat → BT L) (hm : Bad m)
    (hmin : ∀ n h, Bad h → (∀ k, k < n → h k = m k) → size (m n) ≤ size (h n))
    (g : Nat → BT L) (hg : ∀ k, ∃ i, Child (g k) (m i)) :
    ∃ i j, i < j ∧ BTEmb (g i) (g j) := by
  apply Classical.byContradiction
  intro hbad
  have hgb : Bad g := fun i j hij he => hbad ⟨i, j, hij, he⟩
  have ⟨idx, hidx⟩ : ∃ idx : Nat → Nat, ∀ k, Child (g k) (m (idx k)) :=
    ⟨fun k => Classical.choose (hg k), fun k => Classical.choose_spec (hg k)⟩
  -- the least index of `m` that `g` touches, at `k0`
  obtain ⟨k0, -, hk0⟩ := exists_min (fun _ : Nat => True) idx 0 trivial
  have hh : Bad (splice m g (idx k0) k0) := by
    intro i j hij he
    simp only [splice] at he
    by_cases hj : j < idx k0
    · rw [ite_eq_left (by omega : i < idx k0), ite_eq_left hj] at he
      exact hm i j hij he
    · rw [ite_eq_right hj] at he
      by_cases hi : i < idx k0
      · rw [ite_eq_left hi] at he
        have hle := hk0 (k0 + (j - idx k0)) trivial
        exact hm i _ (by omega) ((hidx (k0 + (j - idx k0))).emb he)
      · rw [ite_eq_right hi] at he
        exact hgb _ _ (by omega) he
  have h1 := hmin (idx k0) _ hh (fun k hk => by simp only [splice]; rw [ite_eq_left hk])
  have h2 : splice m g (idx k0) k0 (idx k0) = g k0 := by
    simp only [splice]; rw [ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Nat.add_zero]
  have h3 := (hidx k0).size_lt
  rw [h2] at h1
  omega

/-! ## 4. No bad sequence -/

theorem no_bad (ls : List L) (hls : ∀ a : L, a ∈ ls) (t : Nat → BT L) : ¬ Bad t := by
  intro hbad
  obtain ⟨m, hm, hmin⟩ := exists_minBad t hbad
  by_cases hnode : ∃ N, ∀ i, N ≤ i → ∃ a b, m i = .node a b
  · -- past `N` all the terms are nodes
    obtain ⟨N, hN⟩ := hnode
    have hC : ∀ i, N ≤ i → Child (lft (m i)) (m i) ∧ Child (rgt (m i)) (m i) := by
      intro i hi
      obtain ⟨a, b, hab⟩ := hN i hi
      rw [hab]
      exact ⟨⟨a, b, rfl, .inl rfl⟩, ⟨a, b, rfl, .inr rfl⟩⟩
    obtain ⟨φ, hφ, hl⟩ := exists_mono_sub (fun k => lft (m (N + k)))
      (fun ψ => children_good m hm hmin (fun k => lft (m (N + ψ k)))
        (fun k => ⟨_, (hC (N + ψ k) (by omega)).1⟩))
    obtain ⟨i, j, hij, hr⟩ := children_good m hm hmin (fun k => rgt (m (N + φ k)))
      (fun k => ⟨_, (hC (N + φ k) (by omega)).2⟩)
    have hl' : BTEmb (lft (m (N + φ i))) (lft (m (N + φ j))) := hl i j hij
    have hr' : BTEmb (rgt (m (N + φ i))) (rgt (m (N + φ j))) := hr
    apply hm (N + φ i) (N + φ j) (by have := hφ i j hij; omega)
    obtain ⟨a, b, hab⟩ := hN (N + φ i) (by omega)
    obtain ⟨c, d, hcd⟩ := hN (N + φ j) (by omega)
    rw [hab, hcd] at hl' hr'
    rw [hab, hcd]
    exact .node hl' hr'
  · -- infinitely many terms are leaves: two of them are equal
    have hleaf : ∀ N, ∃ i, N ≤ i ∧ ∃ a, a ∈ ls ∧ m i = .leaf a := by
      intro N
      apply Classical.byContradiction
      intro hc; apply hnode; refine ⟨N, fun i hi => ?_⟩
      cases hmi : m i with
      | leaf a => exact absurd ⟨i, hi, a, hls a, hmi⟩ hc
      | node a b => exact ⟨a, b, rfl⟩
    obtain ⟨a, ha⟩ := pigeon ls (fun i a => m i = .leaf a) hleaf
    obtain ⟨i, _, hi⟩ := ha 0
    obtain ⟨j, hj, hj'⟩ := ha (i + 1)
    apply hm i j (by omega)
    rw [hi, hj']
    exact .leaf a

end KruskalBTProof

/-- **Kruskal's theorem for binary trees over finitely many leaves.** -/
theorem kruskalBT : KruskalBT := by
  intro L ls hls t
  apply Classical.byContradiction
  intro h
  exact KruskalBTProof.no_bad ls hls t (fun i j hij he => h ⟨i, j, hij, he⟩)

end Ana
end SkaModel
end Formalization
