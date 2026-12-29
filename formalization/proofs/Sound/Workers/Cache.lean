import proofs.Sound.Workers.Total

/-!
The queue writes a body on every visit, including when the mask stays
unchanged. The last write must use the final masks of all callees. A fixed
point for input sets alone would leave this obligation open.
-/
namespace Formalization.SkaModel.Worker
variable {Map : Type → Type} [HoonMap Map]

abbrev Scans (Map : Type → Type) := Bell → Option (Map Blob × List Nat)

def store (raw : Bell → Raw Map) (l : Masks) (c : Scans Map) (b : Bell) : Scans Map :=
  fun a => if a = b then (raw b).scans l else c a

inductive Writes (g : Graph) (raw : Bell → Raw Map) (more : Bell → List Bell → List Bell) :
    Masks → List Bell → Scans Map → Masks → Scans Map → Prop where
  | stop (l c) : Writes g raw more l [] c l c
  | same {l z b q c d} : g.step l b = l b →
      Writes g raw more l q (store raw l c b) z d → Writes g raw more l (b :: q) c z d
  | grow {l z b q c d} : g.step l b ≠ l b →
      Writes g raw more (g.write l b) (more b q ++ q) (store raw l c b) z d →
      Writes g raw more l (b :: q) c z d

variable {g : Graph} {raw : Bell → Raw Map} {more : Bell → List Bell → List Bell}
    {l z : Masks} {q : List Bell} {c d : Scans Map}

theorem Graph.Run.writes (h : g.Run more l q z) (raw : Bell → Raw Map) (c : Scans Map) :
    ∃ d, Writes g raw more l q c z d := by
  induction h generalizing c with
  | stop => exact ⟨_, .stop _ _⟩
  | @same l z b q he _ ih =>
    obtain ⟨_, hd⟩ := ih (store raw l c b)
    exact ⟨_, .same he hd⟩
  | @grow l z b q he _ ih =>
    obtain ⟨_, hd⟩ := ih (store raw l c b)
    exact ⟨_, .grow he hd⟩

def Ready (raw : Bell → Raw Map) (order q : List Bell) (l : Masks) (c : Scans Map) :=
  ∀ a ∈ order, a ∉ q → c a = (raw a).scans l

theorem Ready.pop {order : List Bell} {b : Bell} (h : Ready raw order (b :: q) l c) :
    Ready raw order q l (store raw l c b) := by
  intro a ha hn
  by_cases he : a = b
  · subst a; simp [store]
  · simpa [store, he] using h a ha (by simp [he, hn])

theorem Writes.final (h : Writes g raw more l q c z d)
    (hm : ∀ b q a, a ∈ more b q ↔ a ∈ g.order ∧ (raw a).Calls b ∧ a ∉ q)
    (hr : Ready raw g.order q l c) : Ready raw g.order [] z d := by
  induction h with
  | stop => exact hr
  | same _ _ ih => exact ih hr.pop
  | @grow l z b q c d _ _ ih =>
    apply ih
    intro a ha hn
    simp only [List.mem_append, not_or] at hn
    have nc : ¬ (raw a).Calls b := fun e => hn.1 ((hm b q a).mpr ⟨ha, e, hn.2⟩)
    rw [hr.pop a ha hn.2]
    exact walk_local (k := b) (fun i hi => by simp [Graph.write, hi]) _ _
      (fun i x hx he => nc ⟨i,x,hx,he⟩) _ _

theorem Writes.outside (h : Writes g raw more l q c z d)
    (hm : ∀ b q, more b q ⊆ g.order) (hq : q ⊆ g.order)
    (a : Bell) (ha : a ∉ g.order) : d a = c a := by
  induction h with
  | stop => rfl
  | @same l z b q c d _ _ ih =>
    have ne : a ≠ b := by rintro rfl; exact ha (hq (by simp))
    rw [ih (fun _ hx => hq (.tail _ hx))]
    simp [store, ne]
  | @grow l z b q c d _ _ ih =>
    have ne : a ≠ b := by rintro rfl; exact ha (hq (by simp))
    have hs : more b q ++ q ⊆ g.order := by
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hm _ _ hk
      · exact hq (.tail _ hk)
    rw [ih hs]
    simp [store, ne]

theorem batch_cached (order : List Bell) (raw : Bell → Raw Map)
    (ok : ∀ b ∈ order, WalkOK (raw b).bl (raw b).revTopo)
    (base : Masks) (old : Scans Map) (more : Bell → List Bell → List Bell)
    (hm : ∀ b q a, a ∈ more b q ↔ a ∈ order ∧ (raw a).Calls b ∧ a ∉ q) :
    let g := batch order raw ok
    ∃ z d, Writes g raw more (g.start base) order old z d ∧
      (∀ b ∈ order, ∃ out saw, d b = some (out,saw) ∧ (raw b).scans z = some (out,saw) ∧
        z b = demand (raw b).width saw) ∧
      (∀ b, b ∉ order → z b = base b ∧ d b = old b) ∧
      ∀ m, g.Solution base m → Extends z m := by
  obtain ⟨z,hz,hfix,hbase,hmin⟩ := batch_terminates order raw ok base more hm
  obtain ⟨d, hd⟩ := hz.writes raw old
  have hf := hd.final hm (fun _ hb hn => False.elim (hn hb))
  refine ⟨z,d,hd,?_,?_,hmin⟩
  · intro b hb
    obtain ⟨out,saw,h⟩ := (raw b).valid (ok b hb) z
    refine ⟨out,saw,(hf b hb (by simp)).trans h,h,?_⟩
    rw [hfix b hb, Raw.reads, h]
  · intro b hb
    exact ⟨hbase b hb, hd.outside (fun i q a ha => ((hm i q a).mp ha).1) (List.Subset.refl _) b hb⟩

end Formalization.SkaModel.Worker
