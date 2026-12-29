import proofs.Sound.Nary.Growth

/-!
# The second loop of `+compile-nary`

Only members of the newly discovered graph change. Masks for other bells
remain the starting masks, including cached nary entries and drivers. A strict
update removes at least one input position from the finite set of positions
still available. An unchanged update shortens the queue. No acyclicity
assumption is made on the call graph.
-/

namespace Formalization.SkaModel.Nary

structure Graph where
  order : List Bell
  width : Bell → Nat
  callers : Bell → List Bell
  step : Masks → Masks
  closed : ∀ b k, k ∈ callers b → k ∈ order
  mono : ∀ {l l'}, Extends l l' → ∀ b, b ∈ order → ∀ i, step l b i = true → step l' b i = true
  bound : ∀ l b, b ∈ order → ∀ i, step l b i = true → i < width b
  localStep : ∀ l l' b k, k ∈ order → k ∉ callers b → (∀ a, a ≠ b → l a = l' a) →
    step l k = step l' k

namespace Graph

def write (g : Graph) (l : Masks) (b : Bell) : Masks :=
  fun a => if a = b then g.step l b else l a

def start (g : Graph) (base : Masks) : Masks :=
  fun a => if a ∈ g.order then fun _ => false else base a

def Solution (g : Graph) (base l : Masks) : Prop :=
  (∀ b, b ∈ g.order → l b = g.step l b) ∧ (∀ b, b ∉ g.order → l b = base b)

structure Pending (g : Graph) (base l : Masks) (q : List Bell) : Prop where
  inside : q ⊆ g.order
  fixed : ∀ b, b ∉ g.order → l b = base b
  below : ∀ b, b ∈ g.order → ∀ i, l b i = true → g.step l b i = true
  ready : ∀ b, b ∈ g.order → b ∉ q → l b = g.step l b
  least : ∀ z, g.Solution base z → Extends l z

variable {g : Graph} {base l : Masks} {b : Bell} {q : List Bell}

theorem initial (g : Graph) (base : Masks) : g.Pending base (g.start base) g.order where
  inside := List.Subset.refl _
  fixed := fun b h => by simp [start, h]
  below := fun b h i => by simp [start, h]
  ready := fun _ h hn => False.elim (hn h)
  least := by
    intro z hz b i h
    by_cases hb : b ∈ g.order
    · simp [start, hb] at h
    · rw [hz.2 b hb]
      simpa [start, hb] using h

theorem grows (h : g.Pending base l (b :: q)) : Extends l (g.write l b) := by
  intro a i hi
  by_cases e : a = b
  · subst a
    simpa [write] using h.below b (h.inside (by simp)) i hi
  · simpa [write, e] using hi

/-- `more` may be any enumeration of the new pending callers. -/
def Requeue (g : Graph) (b : Bell) (q more : List Bell) : Prop :=
  ∀ a, a ∈ more ↔ a ∈ g.callers b ∧ a ∉ q

theorem changed (h : g.Pending base l (b :: q)) {more} (hm : g.Requeue b q more) :
    g.Pending base (g.write l b) (more ++ q) := by
  have hb : b ∈ g.order := h.inside (by simp)
  have away : ∀ a, a ≠ b → (g.write l b) a = l a := by
    intro a ha
    simp [write, ha]
  have here : g.write l b b = g.step l b := by simp [write]
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact g.closed b a ((hm a).mp ha).1
    · exact h.inside (.tail _ ha)
  · intro a ha
    exact (away a (by rintro rfl; exact ha hb)).trans (h.fixed a ha)
  · intro a ha i hi
    apply g.mono (grows h) a ha i
    by_cases e : a = b
    · subst a; rwa [here] at hi
    · rw [away a e] at hi
      exact h.below a ha i hi
  · intro a ha hn
    simp only [List.mem_append, not_or] at hn
    have nc : a ∉ g.callers b := fun hc => hn.1 ((hm a).mpr ⟨hc, hn.2⟩)
    rw [g.localStep _ _ b a ha nc away]
    by_cases e : a = b
    · subst a; exact here
    · rw [away a e]; exact h.ready a ha (by simp [e, hn.2])
  · intro z hz a i hi
    by_cases e : a = b
    · subst a; rw [here] at hi
      rw [hz.1 b hb]
      exact g.mono (h.least z hz) b hb i hi
    · rw [away a e] at hi
      exact h.least z hz a i hi

theorem unchanged (h : g.Pending base l (b :: q)) (he : g.step l b = l b) :
    g.Pending base l q where
  inside := fun _ ha => h.inside (.tail _ ha)
  fixed := h.fixed
  below := h.below
  ready := by
    intro a ha hn
    by_cases e : a = b
    · subst a; exact he.symm
    · exact h.ready a ha (by simp [e, hn])
  least := h.least

theorem done (h : g.Pending base l []) :
    g.Solution base l ∧ ∀ z, g.Solution base z → Extends l z :=
  ⟨⟨fun b hb => h.ready b hb (by simp), h.fixed⟩, h.least⟩

def slots (g : Graph) := g.order.flatMap fun a => (List.range (g.width a)).map (Prod.mk a)

def left (l : Masks) (xs : List (Bell × Nat)) : Nat :=
  (xs.filter (fun x => !l x.1 x.2)).length

private theorem left_le {m : Masks} (h : Extends l m) (xs : List (Bell × Nat)) :
    left m xs ≤ left l xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x.1 x.2
    unfold left at *
    cases ha : l x.1 x.2 <;> cases hb : m x.1 x.2 <;> simp_all <;> omega

private theorem left_lt {m : Masks} (h : Extends l m) (xs : List (Bell × Nat)) (i : Nat)
    (hi : (b,i) ∈ xs) (hl : l b i = false) (hm : m b i = true) :
    left m xs < left l xs := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rcases List.mem_cons.mp hi with e | e
    · subst x
      have hh := left_le h xs
      unfold left at *
      simp [hl, hm]; omega
    · have hh := ih e
      have hx := h x.1 x.2
      unfold left at *
      cases ha : l x.1 x.2 <;> cases hb : m x.1 x.2 <;> simp_all <;> omega

theorem progress (h : g.Pending base l (b :: q)) (ne : g.step l b ≠ l b) :
    left (g.write l b) g.slots < left l g.slots := by
  have hb : b ∈ g.order := h.inside (by simp)
  have ex : ∃ i, l b i = false ∧ g.step l b i = true := by
    apply Classical.byContradiction
    intro hn
    apply ne
    funext i
    have hi := h.below b hb i
    have hn : l b i = false → g.step l b i ≠ true := fun h1 h2 => hn ⟨i,h1,h2⟩
    cases hl : l b i <;> cases hs : g.step l b i <;> simp_all
  obtain ⟨i, hi, hs⟩ := ex
  have mem : (b,i) ∈ g.slots :=
    List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨i, List.mem_range.mpr (g.bound l b hb i hs), rfl⟩⟩
  exact left_lt (grows h) _ i mem hi (by simp [write, hs])

/-- Finite evaluations of the queue, parameterized by the enumeration
order of the reverse edges. Requeueing the popped bell is allowed. -/
inductive Run (g : Graph) (more : Bell → List Bell → List Bell) :
    Masks → List Bell → Masks → Prop where
  | stop (l : Masks) : Run g more l [] l
  | same {l z : Masks} {b : Bell} {q : List Bell} : g.step l b = l b → Run g more l q z → Run g more l (b :: q) z
  | grow {l z : Masks} {b : Bell} {q : List Bell} : g.step l b ≠ l b →
      Run g more (g.write l b) (more b q ++ q) z → Run g more l (b :: q) z

theorem terminates (g : Graph) (base : Masks) (more : Bell → List Bell → List Bell)
    (hm : ∀ b q, g.Requeue b q (more b q)) (l : Masks) (q : List Bell) (h : g.Pending base l q) :
    ∃ z, g.Run more l q z ∧ g.Solution base z ∧ ∀ m, g.Solution base m → Extends z m := by
  cases q with
  | nil => exact ⟨l, .stop _, done h⟩
  | cons b q =>
    by_cases he : g.step l b = l b
    · obtain ⟨z, hz, hz'⟩ := terminates g base more hm l q (unchanged h he)
      exact ⟨z, .same he hz, hz'⟩
    · obtain ⟨z, hz, hz'⟩ := terminates g base more hm (g.write l b) (more b q ++ q)
        (changed h (hm b q))
      exact ⟨z, .grow he hz, hz'⟩
termination_by (left l g.slots, q.length)
decreasing_by
  · subst_vars; exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (progress h he)

theorem least_solution (g : Graph) (base : Masks) (more : Bell → List Bell → List Bell)
    (hm : ∀ b q, g.Requeue b q (more b q)) :
    ∃ z, g.Run more (g.start base) g.order z ∧ g.Solution base z ∧
      ∀ m, g.Solution base m → Extends z m :=
  terminates g base more hm _ _ (initial g base)

end Graph
end Formalization.SkaModel.Nary
