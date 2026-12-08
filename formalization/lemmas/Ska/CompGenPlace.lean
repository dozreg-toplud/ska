import lemmas.Ska.RawInvCLLabCopy

/-!
# The labels at their places (track B17, 2026-12-09)

`DirFragLabs` (`Glue/DirFrag.lean`) asks the labels of a run's result apart.  The clause the runs
keep is tree-wide (B16 7.1): every label of a live tree sits at one PLACE, its ancestor labels and its
role (a bond, or a fork's yes / no label beside the other), and two trees that share a label have it
at the same place.  This file has the clause and the two facts that make it the nodup:

* `placesL π l`: each entry's label with its place, below the ancestor labels `π`, in the order of
  `entries` (`placesL_fst`); `PlacedL P π l`: every label of `l` at the place `P` gives it (a ghost
  `P` shared by the trees that meet).
* **`nodup_of_placed`**: a tree placed by some `P` with `LabUniq` (track D: at every node bonds at
  distinct labels, forks at distinct yes labels) has its labels apart.  The place tells apart labels
  at different nodes (the ancestor labels differ) and of different roles at one node; `LabUniq`
  does the rest.
* **`placed_copyLazyL`** (mutual with `placed_mergeForks`, `placed_mergeBonds`): `+copy-lazy` of two
  trees placed by one `P` is placed by `P` (it merges forks and bonds at equal labels of one node,
  and keeps the others where they were).  With `Raw.lu_copyLazyL` the result's labels are apart:
  **`nodup_copyLazyL`**.  This is the step B16 found blocking (`copyLazyL` dedupes a shared label only
  where both trees hold it at the same node): with the places, that is every shared label.

TESTED first (`checks/Glue/BakeDirHot.lean`): on the cold class (`Glue.sixCold`) every result of
41,376 runs from 326 `%next` goals, where `shapeOK` code runs, has its labels apart and the goal's
labels at the goal's places.  Not here: the run invariant (fresh labels at `+fork`, `+sect`, parking,
`+kerf`; `+leap`'s `bys`), README Gaps 37.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A label's place: its ancestor labels, and its role: `0` a bond, `1` a fork's yes label (beside
its no label), `2` a fork's no label (beside its yes label). -/
abbrev Place := List Nat × Nat × Nat

mutual
/-- The labels of the entries of `l` with their places, below the ancestor labels `π`. -/
def placesL (π : List Nat) : Lazy S → List (Nat × Place)
  | mk _ f b => placesB π b ++ placesF π f

/-- Those of a list of bonds. -/
def placesB (π : List Nat) : List (Nat × Lazy S) → List (Nat × Place)
  | [] => []
  | (o, l) :: r => ((o, (π, 0, 0)) :: placesL (π ++ [o]) l) ++ placesB π r

/-- Those of a list of forks. -/
def placesF (π : List Nat) : List (ForkE S) → List (Nat × Place)
  | [] => []
  | ((oy, y), (on, n)) :: r =>
    ((oy, (π, 1, on)) :: placesL (π ++ [oy]) y) ++ ((on, (π, 2, oy)) :: placesL (π ++ [on]) n) ++ placesF π r
end

mutual
/-- **The places' labels are the entries' labels.** -/
theorem placesL_fst : ∀ (π : List Nat) (l : Lazy S), (placesL π l).map Prod.fst = (entries l).map Prod.fst
  | π, mk s f b => by simp only [placesL, entries, List.map_append, placesB_fst π b, placesF_fst π f]

theorem placesB_fst : ∀ (π : List Nat) (b : List (Nat × Lazy S)),
    (placesB π b).map Prod.fst = (bondEntries b).map Prod.fst
  | π, [] => rfl
  | π, (o, l) :: r => by
    simp only [placesB, bondEntries, List.map_append, List.map_cons, placesL_fst _ l, placesB_fst π r]

theorem placesF_fst : ∀ (π : List Nat) (f : List (ForkE S)),
    (placesF π f).map Prod.fst = (forkEntries f).map Prod.fst
  | π, [] => rfl
  | π, ((oy, y), (on, n)) :: r => by
    simp only [placesF, forkEntries, List.map_append, List.map_cons, placesL_fst _ y, placesL_fst _ n,
      placesF_fst π r]
end

mutual
/-- **A place lies below the ancestor labels it was taken under.** -/
theorem placesL_pre : ∀ (π : List Nat) (l : Lazy S) (z : Nat × Place), z ∈ placesL π l → π <+: z.2.1
  | π, mk s f b, z, h => by
    rw [placesL, List.mem_append] at h
    rcases h with h | h
    · exact placesB_pre π b z h
    · exact placesF_pre π f z h

theorem placesB_pre : ∀ (π : List Nat) (b : List (Nat × Lazy S)) (z : Nat × Place), z ∈ placesB π b → π <+: z.2.1
  | π, [], z, h => by simp [placesB] at h
  | π, (o, l) :: r, z, h => by
    rw [placesB] at h
    simp only [List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.prefix_refl _
    · exact (List.prefix_append π [o]).trans (placesL_pre _ l z h)
    · exact placesB_pre π r z h

theorem placesF_pre : ∀ (π : List Nat) (f : List (ForkE S)) (z : Nat × Place), z ∈ placesF π f → π <+: z.2.1
  | π, [], z, h => by simp [placesF] at h
  | π, ((oy, y), (on, n)) :: r, z, h => by
    rw [placesF] at h
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | rfl | h | h
    · exact List.prefix_refl _
    · exact (List.prefix_append π [oy]).trans (placesL_pre _ y z h)
    · exact List.prefix_refl _
    · exact (List.prefix_append π [on]).trans (placesL_pre _ n z h)
    · exact placesF_pre π r z h
end

theorem pre_ne {π : List Nat} {o : Nat} {p : List Nat} (h : (π ++ [o]) <+: p) : p ≠ π := by
  rintro rfl
  have := h.length_le
  simp at this
  omega

theorem pre_eq {π : List Nat} {o o' : Nat} {p : List Nat} (h : (π ++ [o]) <+: p) (h' : (π ++ [o']) <+: p) :
    o = o' := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', e⟩ := h'
  simp only [List.append_assoc, List.singleton_append] at e
  exact ((List.cons.inj (List.append_cancel_left e)).1).symm

/-! ## The slots of a node -/

/-- The slots of a node: each bond, and each fork's two branches, with its label, place and tree. -/
def slots (π : List Nat) (f : List (ForkE S)) (b : List (Nat × Lazy S)) : List (Nat × Place × Lazy S) :=
  b.map (fun e => (e.1, ((π, 0, 0) : Place), e.2)) ++
    f.flatMap fun x => [(x.1.1, ((π, 1, x.2.1) : Place), x.1.2), (x.2.1, ((π, 2, x.1.1) : Place), x.2.2)]

/-- The places of a list of slots. -/
def slotPlaces (π : List Nat) (sl : List (Nat × Place × Lazy S)) : List (Nat × Place) :=
  sl.flatMap fun x => (x.1, x.2.1) :: placesL (π ++ [x.1]) x.2.2

theorem placesB_slots (π : List Nat) : ∀ (b : List (Nat × Lazy S)),
    placesB π b = slotPlaces π (b.map fun e => (e.1, ((π, 0, 0) : Place), e.2))
  | [] => rfl
  | (o, l) :: r => by
    rw [placesB, placesB_slots π r]
    simp [slotPlaces]

theorem placesF_slots (π : List Nat) : ∀ (f : List (ForkE S)),
    placesF π f = slotPlaces π (f.flatMap fun x =>
      [(x.1.1, ((π, 1, x.2.1) : Place), x.1.2), (x.2.1, ((π, 2, x.1.1) : Place), x.2.2)])
  | [] => rfl
  | ((oy, y), (on, n)) :: r => by
    rw [placesF, placesF_slots π r]
    simp [slotPlaces]

theorem placesL_slots (π : List Nat) (s : Sure S) (f : List (ForkE S)) (b : List (Nat × Lazy S)) :
    placesL π (mk s f b) = slotPlaces π (slots π f b) := by
  rw [placesL, placesB_slots, placesF_slots, slots, slotPlaces, slotPlaces, slotPlaces, List.flatMap_append]

theorem mem_slotPlaces {π : List Nat} {sl : List (Nat × Place × Lazy S)} {z : Nat × Place} :
    z ∈ slotPlaces π sl ↔ ∃ x ∈ sl, z = (x.1, x.2.1) ∨ z ∈ placesL (π ++ [x.1]) x.2.2 := by
  simp only [slotPlaces, List.mem_flatMap, List.mem_cons]

/-! ## Placed trees -/

/-- **Every label of `l` sits at the place `P` gives it** (below the ancestor labels `π`). -/
def PlacedL (P : Nat → Place) (π : List Nat) (l : Lazy S) : Prop := ∀ z ∈ placesL π l, P z.1 = z.2

/-- A bond placed at `π`. -/
def PlacedB (P : Nat → Place) (π : List Nat) (e : Nat × Lazy S) : Prop :=
  P e.1 = (π, 0, 0) ∧ PlacedL P (π ++ [e.1]) e.2

/-- A fork placed at `π`. -/
def PlacedF (P : Nat → Place) (π : List Nat) (x : ForkE S) : Prop :=
  P x.1.1 = (π, 1, x.2.1) ∧ P x.2.1 = (π, 2, x.1.1) ∧ PlacedL P (π ++ [x.1.1]) x.1.2 ∧
    PlacedL P (π ++ [x.2.1]) x.2.2

/-- **A node is placed when its bonds and forks are.** -/
theorem placed_mk {P : Nat → Place} {π : List Nat} {s : Sure S} {f : List (ForkE S)} {b : List (Nat × Lazy S)} :
    PlacedL P π (mk s f b) ↔ (∀ e ∈ b, PlacedB P π e) ∧ ∀ x ∈ f, PlacedF P π x := by
  unfold PlacedL
  rw [placesL_slots]
  constructor
  · intro h
    have H : ∀ x ∈ slots π f b, P x.1 = x.2.1 ∧ PlacedL P (π ++ [x.1]) x.2.2 := fun x hx =>
      ⟨h _ (mem_slotPlaces.mpr ⟨x, hx, Or.inl rfl⟩), fun z hz => h z (mem_slotPlaces.mpr ⟨x, hx, Or.inr hz⟩)⟩
    refine ⟨fun e he => H _ (List.mem_append_left _ (List.mem_map_of_mem he)), fun x hx => ?_⟩
    have h1 := H (x.1.1, ((π, 1, x.2.1) : Place), x.1.2)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
    have h2 := H (x.2.1, ((π, 2, x.1.1) : Place), x.2.2)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · rintro ⟨hb, hf⟩ z hz
    obtain ⟨x, hx, hz⟩ := mem_slotPlaces.mp hz
    have H : P x.1 = x.2.1 ∧ PlacedL P (π ++ [x.1]) x.2.2 := by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact hb e he
      · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨p1, p2, p3, p4⟩ := hf y hy
        rcases hx with rfl | rfl
        · exact ⟨p1, p3⟩
        · exact ⟨p2, p4⟩
    rcases hz with rfl | hz
    · exact H.1
    · exact H.2 z hz

/-! ## Placed with `LabUniq`: the labels apart -/

/-- **The slots' labels and places apart give the labels apart**, at a node whose slots and trees
are placed. -/
theorem nodup_slots (P : Nat → Place) (π : List Nat) : ∀ (sl : List (Nat × Place × Lazy S)),
    (sl.map (·.1)).Nodup → (∀ x ∈ sl, x.2.1.1 = π ∧ P x.1 = x.2.1) →
    (∀ x ∈ sl, ((placesL (π ++ [x.1]) x.2.2).map Prod.fst).Nodup ∧ PlacedL P (π ++ [x.1]) x.2.2) →
    ((slotPlaces π sl).map Prod.fst).Nodup
  | [], _, _, _ => by simp [slotPlaces]
  | x :: rest, hn, hp, hs => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hp0 := hp x List.mem_cons_self
    have hs0 := hs x List.mem_cons_self
    have hpr : ∀ y ∈ rest, y.2.1.1 = π ∧ P y.1 = y.2.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hsr := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have IH := nodup_slots P π rest hn.2 hpr hsr
    -- a place in the rest: at a root slot of the rest, or below one
    have R : ∀ z ∈ slotPlaces π rest, P z.1 = z.2 ∧ ((z.2.1 = π ∧ z.1 ∈ rest.map (·.1)) ∨
        ∃ y ∈ rest, (π ++ [y.1]) <+: z.2.1) := by
      intro z hz
      obtain ⟨y, hy, hz⟩ := mem_slotPlaces.mp hz
      rcases hz with rfl | hz
      · exact ⟨(hpr y hy).2, Or.inl ⟨(hpr y hy).1, List.mem_map_of_mem hy⟩⟩
      · exact ⟨(hsr y hy).2 z hz, Or.inr ⟨y, hy, placesL_pre _ _ z hz⟩⟩
    have D : ∀ z ∈ placesL (π ++ [x.1]) x.2.2, P z.1 = z.2 ∧ (π ++ [x.1]) <+: z.2.1 :=
      fun z hz => ⟨hs0.2 z hz, placesL_pre _ _ z hz⟩
    simp only [slotPlaces, List.flatMap_cons, List.cons_append, List.map_cons, List.map_append,
      List.nodup_cons, List.mem_append, List.nodup_append] at IH ⊢
    rw [← slotPlaces] at IH ⊢
    refine ⟨?_, hs0.1, IH, ?_⟩
    · rintro (h | h)
      · obtain ⟨z, hz, e⟩ := List.mem_map.mp h
        obtain ⟨Pz, pz⟩ := D z hz
        rw [e, hp0.2] at Pz
        exact pre_ne pz (by rw [← Pz, hp0.1])
      · obtain ⟨z, hz, e⟩ := List.mem_map.mp h
        obtain ⟨Pz, hz'⟩ := R z hz
        rcases hz' with ⟨_, hm⟩ | ⟨y, hy, py⟩
        · exact hn.1 (e ▸ hm)
        · rw [e, hp0.2] at Pz
          exact pre_ne py (by rw [← Pz, hp0.1])
    · intro a ha c hc hac
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      obtain ⟨Pz, pz⟩ := D z hz
      obtain ⟨Pw, hw'⟩ := R w hw
      have e : z.2 = w.2 := by rw [← Pz, ← Pw, hac]
      rcases hw' with ⟨rw', _⟩ | ⟨y, hy, py⟩
      · exact pre_ne pz (by rw [e, rw'])
      · rw [← e] at py
        exact hn.1 (pre_eq pz py ▸ List.mem_map_of_mem hy)

/-- **The labels of a placed node's forks are apart** when its yes labels are: a no label sits beside
its yes label, and a yes label's role is not a no label's. -/
theorem forkLabs_nodup (P : Nat → Place) (π : List Nat) : ∀ (f : List (ForkE S)), (f.map (·.1.1)).Nodup →
    (∀ x ∈ f, P x.1.1 = (π, 1, x.2.1) ∧ P x.2.1 = (π, 2, x.1.1)) → (f.flatMap fun x => [x.1.1, x.2.1]).Nodup
  | [], _, _ => by simp
  | x :: r, hn, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    have h0 := hp x List.mem_cons_self
    have IH := forkLabs_nodup P π r hn.2 (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hy1 : ∀ y ∈ r, x.1.1 ≠ y.1.1 := fun y hy e => hn.1 (e ▸ List.mem_map_of_mem hy)
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, IH⟩
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · have := h0.2; rw [← e, h0.1] at this; simp at this
      · obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hm
        have hyp := hp y (List.mem_cons_of_mem _ hy)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with e | e
        · exact hy1 y hy e
        · have := hyp.2; rw [← e, h0.1] at this; simp at this
    · intro hm
      obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hm
      have hyp := hp y (List.mem_cons_of_mem _ hy)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e
      · have := hyp.1; rw [← e, h0.2] at this; simp at this
      · have := hyp.2; rw [← e, h0.2] at this
        simp only [Prod.mk.injEq, true_and] at this
        exact hy1 y hy this

/-- **The slots of a placed node with `LabUniq` at its root have their labels apart**: bonds and yes
labels by `LabUniq`, no labels by their place (beside their yes label), roles by place. -/
theorem slots_nodup {P : Nat → Place} {π : List Nat} {f : List (ForkE S)} {b : List (Nat × Lazy S)}
    (hb : ∀ e ∈ b, PlacedB P π e) (hf : ∀ x ∈ f, PlacedF P π x) (nb : (b.map (·.1)).Nodup)
    (nf : (f.map (·.1.1)).Nodup) : ((slots π f b).map (·.1)).Nodup := by
  have e1 : (slots π f b).map (·.1) = b.map (·.1) ++ f.flatMap fun x => [x.1.1, x.2.1] := by
    simp [slots, List.map_flatMap]
  rw [e1, List.nodup_append]
  refine ⟨nb, forkLabs_nodup P π f nf (fun x hx => ⟨(hf x hx).1, (hf x hx).2.1⟩), ?_⟩
  intro a ha c hc hac
  subst hac
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hc
  have pe := (hb e he).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · have := (hf x hx).1; rw [← hm, pe] at this; simp at this
  · have := (hf x hx).2.1; rw [← hm, pe] at this; simp at this

mutual
/-- **A placed tree with `LabUniq` has its labels apart.** -/
theorem nodup_of_placed (P : Nat → Place) : ∀ (π : List Nat) (l : Lazy S), PlacedL P π l → Raw.LabUniq l →
    ((placesL π l).map Prod.fst).Nodup
  | π, mk s f b, hP, hu => by
    obtain ⟨nb, nf, ub, uf⟩ := (Raw.labUniq_mk s f b).mp hu
    obtain ⟨hb, hf⟩ := placed_mk.mp hP
    have NB := nodup_placedB P π b (fun e he => ⟨hb e he, ub e he⟩)
    have NF := nodup_placedF P π f (fun x hx => ⟨hf x hx, uf x hx⟩)
    rw [placesL_slots]
    refine nodup_slots P π _ (slots_nodup hb hf nb nf) (fun x hx => ?_) (fun x hx => ?_)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact ⟨rfl, (hb e he).1⟩
      · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨rfl, (hf y hy).1⟩
        · exact ⟨rfl, (hf y hy).2.1⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact ⟨NB e he, (hb e he).2⟩
      · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨(NF y hy).1, (hf y hy).2.2.1⟩
        · exact ⟨(NF y hy).2, (hf y hy).2.2.2⟩

/-- Its run over the bonds. -/
theorem nodup_placedB (P : Nat → Place) : ∀ (π : List Nat) (b : List (Nat × Lazy S)),
    (∀ e ∈ b, PlacedB P π e ∧ Raw.LabUniq e.2) → ∀ e ∈ b, ((placesL (π ++ [e.1]) e.2).map Prod.fst).Nodup
  | π, [], _, e, he => absurd he List.not_mem_nil
  | π, (o, l) :: r, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact nodup_of_placed P _ l (h _ List.mem_cons_self).1.2 (h _ List.mem_cons_self).2
    · exact nodup_placedB P π r (fun e he => h e (List.mem_cons_of_mem _ he)) e he

/-- Its run over the forks. -/
theorem nodup_placedF (P : Nat → Place) : ∀ (π : List Nat) (f : List (ForkE S)),
    (∀ x ∈ f, PlacedF P π x ∧ Raw.LabUniq x.1.2 ∧ Raw.LabUniq x.2.2) → ∀ x ∈ f,
      ((placesL (π ++ [x.1.1]) x.1.2).map Prod.fst).Nodup ∧ ((placesL (π ++ [x.2.1]) x.2.2).map Prod.fst).Nodup
  | π, [], _, x, hx => absurd hx List.not_mem_nil
  | π, ((oy, y), (on, n)) :: r, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have h0 := h _ List.mem_cons_self
      exact ⟨nodup_of_placed P _ y h0.1.2.2.1 h0.2.1, nodup_of_placed P _ n h0.1.2.2.2 h0.2.2⟩
    · exact nodup_placedF P π r (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx
end

/-- **The entries' labels of a placed tree with `LabUniq` are apart.** -/
theorem entries_nodup_of_placed {P : Nat → Place} {π : List Nat} {l : Lazy S} (hP : PlacedL P π l)
    (hu : Raw.LabUniq l) : ((entries l).map Prod.fst).Nodup := by
  rw [← placesL_fst π l]; exact nodup_of_placed P π l hP hu

end Comp
end SkaModel
end Formalization
