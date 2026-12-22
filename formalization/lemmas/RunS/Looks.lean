import lemmas.Run.Model.Ska.CompModel

/-!
# `+looks`: the one order of every fold over a look set (track RN1, run 39, the Hoon round of 2026-12-22)

The Hoon: `++  looks  |=(lok=(set @) (sort ~(tap in lok) gth))`, and each of the eight folds over a look set is
`%+  roll  (looks lok)`.  The model: `looks lok = looksL (HoonSet.toList lok)` (`CompModel.lean`), where
`looksL` puts the members of a list, each once, into a list that falls.

What is proved here:
* `mem_looks`: the members of `looks lok` are the members of the set;
* `looks_desc`: the list falls strictly (a look below another look has the larger axis, so it comes first);
* `looks_ext`: TWO SETS WITH THE SAME MEMBERS HAVE THE SAME LIST, whatever their raw lists are: the order of
  the treap is not read;
* `looksL_perm`: on a list without repeats `looksL` is a permutation, so it is `(sort .. gth)` of it: the
  one list that falls and has the same members (`desc_ext`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

/-- A list of axes that falls strictly. -/
def Desc (l : List Nat) : Prop := l.Pairwise (fun a b => b < a)

theorem mem_looksIns (x y : Nat) (l : List Nat) : y ∈ looksIns x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [looksIns]
  | cons a r ih =>
    unfold looksIns
    by_cases h1 : a < x
    · simp [h1]
    · by_cases h2 : a = x
      · subst h2; simp
      · simp only [h1, h2, if_false, List.mem_cons, ih]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem mem_looksL (y : Nat) (l : List Nat) : y ∈ looksL l ↔ y ∈ l := by
  induction l with
  | nil => simp [looksL]
  | cons a r ih =>
    show y ∈ looksIns a (looksL r) ↔ _
    rw [mem_looksIns, ih]; simp

theorem looksIns_desc (x : Nat) {l : List Nat} (h : Desc l) : Desc (looksIns x l) := by
  induction l with
  | nil => simp [looksIns, Desc]
  | cons a r ih =>
    unfold Desc at h ih ⊢
    rw [List.pairwise_cons] at h
    unfold looksIns
    by_cases h1 : a < x
    · simp only [h1, if_true]
      refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 h⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact Nat.lt_trans (h.1 b hb) h1
    · by_cases h2 : a = x
      · subst h2
        simp only [Nat.lt_irrefl, if_false, if_true]
        exact List.pairwise_cons.2 h
      · simp only [h1, h2, if_false]
        refine List.pairwise_cons.2 ⟨?_, ih h.2⟩
        intro b hb
        rcases (mem_looksIns x b r).1 hb with rfl | hb
        · omega
        · exact h.1 b hb

theorem looksL_desc (l : List Nat) : Desc (looksL l) := by
  induction l with
  | nil => simp [looksL, Desc]
  | cons a r ih => exact looksIns_desc a ih

/-- **A falling list is fixed by its members.** -/
theorem desc_ext : ∀ {a b : List Nat}, Desc a → Desc b → (∀ y, y ∈ a ↔ y ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: r, y :: s, ha, hb, h => by
    unfold Desc at ha hb
    rw [List.pairwise_cons] at ha hb
    have hxy : x = y := by
      have h1 := (h x).1 (by simp)
      have h2 := (h y).2 (by simp)
      rcases List.mem_cons.1 h1 with e | h1
      · exact e
      · rcases List.mem_cons.1 h2 with e | h2
        · exact e.symm
        · have := hb.1 x h1; have := ha.1 y h2; omega
    subst hxy
    have : r = s := by
      apply desc_ext ha.2 hb.2
      intro z
      constructor
      · intro hz
        rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with e | hz'
        · have := ha.1 z hz; omega
        · exact hz'
      · intro hz
        rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with e | hz'
        · have := hb.1 z hz; omega
        · exact hz'
    rw [this]

/-- **Two lists with the same members have the same list of looks.** -/
theorem looksL_ext {l l' : List Nat} (h : ∀ y, y ∈ l ↔ y ∈ l') : looksL l = looksL l' :=
  desc_ext (looksL_desc l) (looksL_desc l') (fun y => by rw [mem_looksL, mem_looksL]; exact h y)

/-- A list that falls is its own list of looks. -/
theorem looksL_of_desc {l : List Nat} (h : Desc l) : looksL l = l :=
  desc_ext (looksL_desc l) h (fun y => mem_looksL y l)

theorem looksIns_perm {x : Nat} {l : List Nat} (h : x ∉ l) : (looksIns x l).Perm (x :: l) := by
  induction l with
  | nil => simp [looksIns]
  | cons a r ih =>
    unfold looksIns
    have hne : a ≠ x := fun e => h (by simp [e])
    have hr : x ∉ r := fun e => h (List.mem_cons_of_mem _ e)
    by_cases h1 : a < x
    · simp [h1]
    · simp only [h1, hne, if_false]
      exact ((ih hr).cons a).trans (List.Perm.swap x a r)

/-- On a list without repeats the list of looks is a permutation of it: with `looksL_desc` it is the list
sorted by `gth`. -/
theorem looksL_perm {l : List Nat} (h : l.Nodup) : (looksL l).Perm l := by
  induction l with
  | nil => simp [looksL]
  | cons a r ih =>
    rw [List.nodup_cons] at h
    show (looksIns a (looksL r)).Perm (a :: r)
    exact (looksIns_perm (fun e => h.1 ((mem_looksL a r).1 e))).trans ((ih h.2).cons a)

@[simp] theorem looksL_nil : looksL [] = [] := rfl

variable {S : Type} [HoonSet S]

@[simp] theorem mem_looks (y : Nat) (lok : S) : y ∈ looks lok ↔ y ∈ HoonSet.toList lok :=
  mem_looksL y _

theorem looks_desc (lok : S) : Desc (looks lok) := looksL_desc _

/-- A test of every look reads the members only. -/
theorem all_looks (lok : S) (f : Nat → Bool) : (looks lok).all f = (HoonSet.toList lok).all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h x hx => h x ((mem_looks x lok).2 hx), fun h x hx => h x ((mem_looks x lok).1 hx)⟩

theorem any_looks (lok : S) (f : Nat → Bool) : (looks lok).any f = (HoonSet.toList lok).any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, (mem_looks x lok).1 hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, (mem_looks x lok).2 hx, h⟩⟩

/-- **Two sets with the same members have the same list of looks**: the order of the treap is not read. -/
theorem looks_ext {S' : Type} [HoonSet S'] {a : S} {b : S'}
    (h : ∀ y, y ∈ HoonSet.toList a ↔ y ∈ HoonSet.toList b) : looks a = looks b :=
  looksL_ext h

/-- The list of looks from the members alone. -/
theorem looks_eq_of_mem {lok : S} {l : List Nat} (hl : Desc l) (h : ∀ y, y ∈ l ↔ y ∈ HoonSet.toList lok) :
    looks lok = l :=
  desc_ext (looks_desc lok) hl (fun y => by rw [mem_looks]; exact (h y).symm)

theorem looks_eq_nil {lok : S} : looks lok = [] ↔ HoonSet.toList lok = [] := by
  constructor
  · intro h
    cases e : HoonSet.toList lok with
    | nil => rfl
    | cons x r =>
      have : x ∈ looks lok := (mem_looks x lok).2 (by rw [e]; simp)
      rw [h] at this; cases this
  · intro h; unfold looks; rw [h]; rfl

@[simp] theorem looks_empty : looks (HoonSet.empty : S) = [] :=
  looks_eq_nil.2 (by
    cases e : HoonSet.toList (HoonSet.empty : S) with
    | nil => rfl
    | cons x r => exact absurd (by rw [e]; simp) (HoonSet.mem_empty (S := S) x))

theorem looks_setOne (x : Nat) : looks (setOne x : S) = [x] :=
  looks_eq_of_mem (by simp [Desc]) (fun y => by
    unfold setOne
    rw [HoonSet.mem_put]
    simp [HoonSet.mem_empty])

end Comp
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Comp.looks_ext
#print axioms Formalization.SkaModel.Comp.looksL_perm
#print axioms Formalization.SkaModel.Comp.looks_desc
