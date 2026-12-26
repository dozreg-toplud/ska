import proofs.Sound.Analysis.PassFuel

/-!
# The fuel of `+sweep` and `+cull`

The loops `sweepLoop` and `liveLoop`, which the model runs on the fuel of the arm around them, each return as soon
as the fuel is above an explicit potential (`sweepLoop_ends`, `liveLoop_ends`, `sweep_ends`, `cull_ends`): the frames
left on the work stack, each one more than its kids, plus, for every identity of the set that is not marked yet, its
number of kids plus 2 (`+sweep`) or plus 1 (`+cull`).
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## 3. The fuel of `+sweep` and `+cull` -/

theorem has_ins_ident (s : M Ident Unit) (i k : Ident) :
    Treap.has (Treap.ins s i) k = if k = i then true else Treap.has s k := by
  unfold Treap.has Treap.ins
  rw [Treap.get_put]
  split <;> simp

/-- The part of an identity of the set that is not marked yet. -/
def leftTerm (s : M Ident Unit) (w : Ident → Nat) (e : Ident × Unit) : Nat :=
  if Treap.has s e.1 = true then 0 else w e.1

/-- What is left to mark: the weight of every listed identity not in `s`. -/
def leftSum (s : M Ident Unit) (w : Ident → Nat) (l : List (Ident × Unit)) : Nat :=
  (l.map (leftTerm s w)).sum

theorem leftSum_ins_le {s : M Ident Unit} {w : Ident → Nat} {i : Ident} :
    ∀ l : List (Ident × Unit), leftSum (Treap.ins s i) w l ≤ leftSum s w l
  | [] => Nat.le_refl _
  | e :: l => by
    simp only [leftSum, List.map_cons, List.sum_cons] at *
    have h1 : leftTerm (Treap.ins s i) w e ≤ leftTerm s w e := by
      unfold leftTerm; rw [has_ins_ident]
      split
      · simp
      · exact Nat.le_refl _
    exact Nat.add_le_add h1 (leftSum_ins_le l)

theorem leftSum_ins_lt {s : M Ident Unit} {w : Ident → Nat} {i : Ident} (hi : ¬ Treap.has s i = true) :
    ∀ l : List (Ident × Unit), (i, ()) ∈ l → leftSum (Treap.ins s i) w l + w i ≤ leftSum s w l
  | [], h => by simp at h
  | e :: l, h => by
    simp only [leftSum, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have h1 : leftTerm (Treap.ins s i) w (i, ()) = 0 := by
        unfold leftTerm; rw [has_ins_ident]; simp
      have h2 : leftTerm s w (i, ()) = w i := by
        unfold leftTerm; simp [hi]
      have := leftSum_ins_le (s := s) (w := w) (i := i) l
      simp only [leftSum] at this
      omega
    · have := leftSum_ins_lt (w := w) hi l h
      have h3 : leftTerm (Treap.ins s i) w e ≤ leftTerm s w e := by
        unfold leftTerm; rw [has_ins_ident]
        split
        · simp
        · exact Nat.le_refl _
      simp only [leftSum] at this
      omega

theorem mem_tap_of_has {s : M Ident Unit} {i : Ident} (h : Treap.has s i = true) : (i, ()) ∈ Treap.tap s := by
  obtain ⟨v, hv⟩ := (Treap.has_iff s i).mp h
  cases v
  exact (Treap.mem_tap s i ()).mpr hv

/-- **The loop of `+cull` returns** as soon as its fuel is above the length of
its queue plus, for every member not live yet, one more than its number of
kids. -/
theorem liveLoop_ends (st : SkaState M R) (members : M Ident Unit) :
    ∀ (n : Nat) (q : List Ident) (live : M Ident Unit),
      q.length + leftSum live (fun k => 1 + (kids st k).length) (Treap.tap members) < n →
      ∃ live', liveLoop st members n q live = some live'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, [], live, _ => ⟨live, by simp [liveLoop]⟩
  | n + 1, i :: q, live, hn => by
    simp only [liveLoop]
    by_cases hc : Treap.has live i = true ∨ Treap.has members i = false
    · rw [ite_eq_left hc]
      refine liveLoop_ends st members n q live ?_
      simp only [List.length_cons] at hn
      omega
    · rw [ite_eq_right hc]
      have hl : ¬ Treap.has live i = true := fun h => hc (Or.inl h)
      have hm : Treap.has members i = true := by
        cases e : Treap.has members i
        · exact absurd (Or.inr e) hc
        · rfl
      have := leftSum_ins_lt (w := fun k => 1 + (kids st k).length) hl _ (mem_tap_of_has hm)
      refine liveLoop_ends st members n _ _ ?_
      simp only [List.length_append, List.length_cons] at hn ⊢
      omega

/-- The frames of the work stack of `+sweep`: each one more than its kids
left. -/
def stackPot (l : List (Ident × List Ident)) : Nat := (l.map (fun e => 1 + e.2.length)).sum

/-- **The loop of `+sweep` returns** as soon as its fuel is above the frames
left (`stackPot`) plus, for every member not seen yet, its number of kids plus
2. -/
theorem sweepLoop_ends (st : SkaState M R) (was : M Ident Unit) :
    ∀ (n : Nat) (seen : M Ident Unit) (l : List (Ident × List Ident)) (out : List Ident),
      stackPot l + leftSum seen (fun k => 2 + (kids st k).length) (Treap.tap was) < n →
      ∃ res, sweepLoop st was n seen l out = some res
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, seen, [], out, _ => ⟨out.reverse, by simp [sweepLoop]⟩
  | n + 1, seen, (i, []) :: rest, out, hn => by
    simp only [sweepLoop]
    refine sweepLoop_ends st was n seen rest (i :: out) ?_
    simp only [stackPot, List.map_cons, List.sum_cons, List.length_nil] at hn ⊢
    omega
  | n + 1, seen, (i, k :: ks) :: rest, out, hn => by
    simp only [sweepLoop]
    by_cases hc : Treap.has seen k = true ∨ Treap.has was k = false
    · rw [ite_eq_left hc]
      refine sweepLoop_ends st was n seen ((i, ks) :: rest) out ?_
      simp only [stackPot, List.map_cons, List.sum_cons, List.length_cons] at hn ⊢
      omega
    · rw [ite_eq_right hc]
      have hl : ¬ Treap.has seen k = true := fun h => hc (Or.inl h)
      have hm : Treap.has was k = true := by
        cases e : Treap.has was k
        · exact absurd (Or.inr e) hc
        · rfl
      have := leftSum_ins_lt (w := fun k => 2 + (kids st k).length) hl _ (mem_tap_of_has hm)
      refine sweepLoop_ends st was n _ _ out ?_
      simp only [stackPot, List.map_cons, List.sum_cons, List.length_cons] at hn ⊢
      omega

/-- **`+sweep` returns** at every fuel above `sweepFuel`. -/
def sweepFuel (id : Ident) (was : M Ident Unit) (st : SkaState M R) : Nat :=
  1 + (kids st id).length + leftSum (Treap.ins (Treap.empty : M Ident Unit) id) (fun k => 2 + (kids st k).length) (Treap.tap was)

theorem sweep_ends {n : Nat} (id : Ident) (was : M Ident Unit) (st : SkaState M R) (h : sweepFuel id was st < n) :
    ∃ res, sweep n id was st = some res := by
  unfold sweep
  refine sweepLoop_ends st was n _ _ [] ?_
  simp only [sweepFuel, stackPot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
  omega

/-- **`+cull` returns** at every fuel above `cullFuel`, for a root on the
stack. -/
def cullFuel (ab : List Ident) (st : SkaState M R) : Nat :=
  1 + leftSum (Treap.empty : M Ident Unit) (fun k => 1 + (kids st k).length) (Treap.tap (Treap.silt ab : M Ident Unit))

theorem cull_ends {n : Nat} {id : Ident} {st : SkaState M R} {ab : List Ident} (hab : above id st.stk = some ab)
    (h : cullFuel ab st < n) : ∃ st', cull n id st = some st' := by
  unfold cull
  rw [hab]
  simp only [Option.bind_some]
  obtain ⟨live', hl⟩ := liveLoop_ends st (Treap.silt ab) n [id] Treap.empty (by
    simp only [cullFuel, List.length_cons, List.length_nil] at h ⊢; omega)
  rw [hl]
  exact ⟨_, rfl⟩

end Ana

end SkaModel
end Formalization
