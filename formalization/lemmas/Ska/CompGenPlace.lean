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
* **`placed_prune`**, **`placed_splitLoop`**, **`placed_intoLoopL`**, **`placed_fromL`**: the steps that
  keep the tree's shape (whole forks and bonds dropped, sure needs changed) keep the places.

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

/-! ## `+copy-lazy` keeps the places -/

mutual
/-- **`+copy-lazy` of two trees placed by one `P` is placed by `P`**: forks and bonds at equal labels
of one node are merged there, the others kept where they were. -/
theorem placed_copyLazyL (P : Nat → Place) : ∀ (o : Nat) (π : List Nat) (a b : Lazy S) (g g' : Gen Map)
    (l : Lazy S), copyLazyL o a b g = some (l, g') → PlacedL P π a → PlacedL P π b → PlacedL P π l
  | o, π, mk s1 f1 b1, second, g, g', l, h, ha, hb => by
    rw [copyLazyL] at h
    obtain ⟨⟨ned, ops⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨_, g2, h2, h⟩ := bind_some h
    obtain ⟨fork, g3, h3, h⟩ := bind_some h
    obtain ⟨bond, g4, h4, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hB1, hF1⟩ := placed_mk.mp ha
    have hb' : PlacedL P π (mk second.sure second.fork second.bond) := by rw [eta]; exact hb
    obtain ⟨hB2, hF2⟩ := placed_mk.mp hb'
    have F : ∀ x ∈ fork, PlacedF P π x := by
      by_cases c1 : second.fork.isEmpty = true
      · rw [if_pos c1, pure_apply] at h3
        simp only [Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact hF1
      · rw [if_neg c1] at h3
        by_cases c2 : f1.isEmpty = true
        · rw [if_pos c2, pure_apply] at h3
          simp only [Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          exact hF2
        · rw [if_neg c2] at h3
          obtain ⟨merged, g5, h5, h3⟩ := bind_some h3
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          have M := placed_mergeForks P π _ (fun k e' hk => by
            obtain ⟨hm, hk'⟩ := Raw.gm_index_get _ hk
            exact ⟨hk', hF2 e' hm⟩) f1 g2 g5 merged h5 hF1
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact M x hx
          · exact hF2 x (List.mem_filter.mp hx).1
    have B : ∀ e ∈ bond, PlacedB P π e := by
      by_cases c1 : second.bond.isEmpty = true
      · rw [if_pos c1, pure_apply] at h4
        simp only [Option.some.injEq, Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        exact hB1
      · rw [if_neg c1] at h4
        by_cases c2 : b1.isEmpty = true
        · rw [if_pos c2, pure_apply] at h4
          simp only [Option.some.injEq, Prod.mk.injEq] at h4
          obtain ⟨rfl, rfl⟩ := h4
          exact hB2
        · rw [if_neg c2] at h4
          obtain ⟨merged, g5, h5, h4⟩ := bind_some h4
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h4
          obtain ⟨rfl, rfl⟩ := h4
          have M := placed_mergeBonds P π _ (fun k e' hk => by
            obtain ⟨hm, hk'⟩ := Raw.gm_index_get _ hk
            exact ⟨hk', hB2 e' hm⟩) b1 g3 g5 merged h5 hB1
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact M e he
          · exact hB2 e (List.mem_filter.mp he).1
    exact placed_mk.mpr ⟨B, F⟩
termination_by structural o π a b g g' l h ha hb => a

/-- Its spin over the forks of the first. -/
theorem placed_mergeForks (P : Nat → Place) (π : List Nat) (idx : Map (ForkE S))
    (hidx : ∀ k e, HoonMap.get idx k = some e → e.1.1 = k ∧ PlacedF P π e) :
    ∀ (l : List (ForkE S)) (g g' : Gen Map) (r : List (ForkE S)),
    mergeForks idx l g = some (r, g') → (∀ x ∈ l, PlacedF P π x) → ∀ x ∈ r, PlacedF P π x
  | [], g, g', r, h, _ => by
    rw [mergeForks] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ h => absurd h List.not_mem_nil
  | ((oy, y), (on, n)) :: rest, g, g', r, h, hq => by
    rw [mergeForks] at h
    obtain ⟨e1, g1, h1, h⟩ := bind_some h
    obtain ⟨r1, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have R := placed_mergeForks P π idx hidx rest g1 g2 r1 h2 (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    have q0 : PlacedF P π ((oy, y), (on, n)) := hq _ List.mem_cons_self
    have E : PlacedF P π e1 := by
      cases hget : HoonMap.get idx oy with
      | none =>
        simp only [hget, pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact q0
      | some v =>
        rcases v with ⟨⟨fst, my⟩, ⟨mon, mn⟩⟩
        simp only [hget] at h1
        by_cases hon : on = mon
        · rw [if_pos hon] at h1
          obtain ⟨y', g3, h3, h1⟩ := bind_some h1
          obtain ⟨n', g4, h4, h1⟩ := bind_some h1
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨hk, I⟩ := hidx _ _ hget
          simp only at hk
          subst hk hon
          exact ⟨q0.1, q0.2.1, placed_copyLazyL P fst _ y my g g3 y' h3 q0.2.2.1 I.2.2.1,
            placed_copyLazyL P on _ n mn g3 g4 n' h4 q0.2.2.2 I.2.2.2⟩
        · rw [if_neg hon] at h1; cases h1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact E
    · exact R x hx
termination_by structural l g g' r h hq => l

/-- Its spin over the bonds of the first. -/
theorem placed_mergeBonds (P : Nat → Place) (π : List Nat) (idx : Map (Nat × Lazy S))
    (hidx : ∀ k e, HoonMap.get idx k = some e → e.1 = k ∧ PlacedB P π e) :
    ∀ (l : List (Nat × Lazy S)) (g g' : Gen Map) (r : List (Nat × Lazy S)),
    mergeBonds idx l g = some (r, g') → (∀ x ∈ l, PlacedB P π x) → ∀ x ∈ r, PlacedB P π x
  | [], g, g', r, h, _ => by
    rw [mergeBonds] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ h => absurd h List.not_mem_nil
  | (ob, l) :: rest, g, g', r, h, hq => by
    rw [mergeBonds] at h
    obtain ⟨e1, g1, h1, h⟩ := bind_some h
    obtain ⟨r1, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have R := placed_mergeBonds P π idx hidx rest g1 g2 r1 h2 (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    have q0 : PlacedB P π (ob, l) := hq _ List.mem_cons_self
    have E : PlacedB P π e1 := by
      cases hget : HoonMap.get idx ob with
      | none =>
        simp only [hget, pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact q0
      | some v =>
        rcases v with ⟨fst, m⟩
        simp only [hget] at h1
        obtain ⟨l', g3, h3, h1⟩ := bind_some h1
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨hk, I⟩ := hidx _ _ hget
        simp only at hk
        subst hk
        exact ⟨q0.1, placed_copyLazyL P fst _ l m g g3 l' h3 q0.2 I.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact E
    · exact R x hx
termination_by structural l g g' r h hq => l
end

/-- **`+copy-lazy` of two trees placed by one `P`, each with `LabUniq`, has its labels apart.** -/
theorem nodup_copyLazyL {P : Nat → Place} {π : List Nat} {o : Nat} {a b l : Lazy S} {g g' : Gen Map}
    (h : copyLazyL o a b g = some (l, g')) (ha : PlacedL P π a) (hb : PlacedL P π b) (ua : Raw.LabUniq a)
    (ub : Raw.LabUniq b) : ((entries l).map Prod.fst).Nodup :=
  entries_nodup_of_placed (placed_copyLazyL P o π a b g g' l h ha hb) (Raw.lu_copyLazyL o a b g g' l h ua ub)

/-! ## The shape-keeping steps keep the places -/

theorem placed_ofSure (P : Nat → Place) {π : List Nat} (s : Sure S) : PlacedL P π (ofSure s) :=
  placed_mk.mpr ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- **`+lazy-prune` keeps the places** (it drops whole forks and bonds). -/
theorem placed_prune {P : Nat → Place} {π : List Nat} {l : Lazy S} (h : PlacedL P π l) :
    PlacedL P π (lazyPrune l) := by
  rcases l with ⟨s, f, b⟩
  obtain ⟨hb, hf⟩ := placed_mk.mp h
  exact placed_mk.mpr ⟨fun e he => hb e (List.mem_filter.mp he).1, fun x hx => hf x (List.mem_filter.mp hx).1⟩

mutual
/-- **`+split` keeps the places**: both halves are the tree's shape (pruned), at the same labels. -/
theorem placed_splitLoop (P : Nat → Place) : ∀ (l : Lazy S) (o : Nat) (g g' : Gen Map) (x : Lazy S × Lazy S)
    (π : List Nat), splitLoop l o g = some (x, g') → PlacedL P π l → PlacedL P π x.1 ∧ PlacedL P π x.2
  | mk s f b, o, g, g', x, π, h, hP => by
    rw [splitLoop] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    cases hfb : (f.isEmpty && b.isEmpty)
    · simp only [hfb, Bool.false_eq_true, if_false] at h
      obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hb, hf⟩ := placed_mk.mp hP
      obtain ⟨F1, F2⟩ := placed_splitForks P f g1 g2 _ π h2 hf
      obtain ⟨B1, B2⟩ := placed_splitBonds P b g2 g3 _ π h3 hb
      exact ⟨placed_prune (placed_mk.mpr ⟨B1, F1⟩), placed_prune (placed_mk.mpr ⟨B2, F2⟩)⟩
    · simp only [hfb, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨placed_ofSure P _, placed_ofSure P _⟩

/-- Its run over the forks. -/
theorem placed_splitForks (P : Nat → Place) : ∀ (f : List (ForkE S)) (g g' : Gen Map)
    (x : List (ForkE S) × List (ForkE S)) (π : List Nat), splitForks f g = some (x, g') →
    (∀ y ∈ f, PlacedF P π y) → (∀ y ∈ x.1, PlacedF P π y) ∧ ∀ y ∈ x.2, PlacedF P π y
  | [], g, g', x, π, h, _ => by
    rw [splitForks] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil⟩
  | ((oy, y), (on, n)) :: rest, g, g', x, π, h, hf => by
    rw [splitForks] at h
    obtain ⟨⟨yh, yt⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨nh, nt⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨⟨rh, rt⟩, g3, h3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have q0 := hf _ List.mem_cons_self
    obtain ⟨Y1, Y2⟩ := placed_splitLoop P y oy g g1 _ _ h1 q0.2.2.1
    obtain ⟨N1, N2⟩ := placed_splitLoop P n on g1 g2 _ _ h2 q0.2.2.2
    obtain ⟨R1, R2⟩ := placed_splitForks P rest g2 g3 _ π h3 (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, q0.2.1, Y1, N1⟩
      · exact R1 z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, q0.2.1, Y2, N2⟩
      · exact R2 z hz

/-- Its run over the bonds. -/
theorem placed_splitBonds (P : Nat → Place) : ∀ (b : List (Nat × Lazy S)) (g g' : Gen Map)
    (x : List (Nat × Lazy S) × List (Nat × Lazy S)) (π : List Nat), splitBonds b g = some (x, g') →
    (∀ e ∈ b, PlacedB P π e) → (∀ e ∈ x.1, PlacedB P π e) ∧ ∀ e ∈ x.2, PlacedB P π e
  | [], g, g', x, π, h, _ => by
    rw [splitBonds] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil⟩
  | (o, l) :: rest, g, g', x, π, h, hb => by
    rw [splitBonds] at h
    obtain ⟨⟨lh, lt⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨rh, rt⟩, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have q0 := hb _ List.mem_cons_self
    obtain ⟨L1, L2⟩ := placed_splitLoop P l o g g1 _ _ h1 q0.2
    obtain ⟨R1, R2⟩ := placed_splitBonds P rest g1 g2 _ π h2 (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, L1⟩
      · exact R1 z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, L2⟩
      · exact R2 z hz
end

mutual
/-- **`+into` keeps the places**: both halves are the tree's shape (pruned), at the same labels. -/
theorem placed_intoLoopL (P : Nat → Place) (axe : Nat) : ∀ (l : Lazy S) (o : Nat) (g g' : Gen Map) (x : Lazy S × Lazy S)
    (π : List Nat), intoLoopL axe l o g = some (x, g') → PlacedL P π l → PlacedL P π x.1 ∧ PlacedL P π x.2
  | mk s f b, o, g, g', x, π, h, hP => by
    rw [intoLoopL] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    cases hfb : (f.isEmpty && b.isEmpty)
    · simp only [hfb, Bool.false_eq_true, if_false] at h
      obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hb, hf⟩ := placed_mk.mp hP
      obtain ⟨F1, F2⟩ := placed_intoForks P axe f g1 g2 _ π h2 hf
      obtain ⟨B1, B2⟩ := placed_intoBonds P axe b g2 g3 _ π h3 hb
      exact ⟨placed_prune (placed_mk.mpr ⟨B1, F1⟩), placed_prune (placed_mk.mpr ⟨B2, F2⟩)⟩
    · simp only [hfb, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨placed_ofSure P _, placed_ofSure P _⟩

/-- Its run over the forks. -/
theorem placed_intoForks (P : Nat → Place) (axe : Nat) : ∀ (f : List (ForkE S)) (g g' : Gen Map)
    (x : List (ForkE S) × List (ForkE S)) (π : List Nat), intoForks axe f g = some (x, g') →
    (∀ y ∈ f, PlacedF P π y) → (∀ y ∈ x.1, PlacedF P π y) ∧ ∀ y ∈ x.2, PlacedF P π y
  | [], g, g', x, π, h, _ => by
    rw [intoForks] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil⟩
  | ((oy, y), (on, n)) :: rest, g, g', x, π, h, hf => by
    rw [intoForks] at h
    obtain ⟨⟨yh, yt⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨nh, nt⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨⟨rh, rt⟩, g3, h3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have q0 := hf _ List.mem_cons_self
    obtain ⟨Y1, Y2⟩ := placed_intoLoopL P axe y oy g g1 _ _ h1 q0.2.2.1
    obtain ⟨N1, N2⟩ := placed_intoLoopL P axe n on g1 g2 _ _ h2 q0.2.2.2
    obtain ⟨R1, R2⟩ := placed_intoForks P axe rest g2 g3 _ π h3 (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, q0.2.1, Y1, N1⟩
      · exact R1 z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, q0.2.1, Y2, N2⟩
      · exact R2 z hz

/-- Its run over the bonds. -/
theorem placed_intoBonds (P : Nat → Place) (axe : Nat) : ∀ (b : List (Nat × Lazy S)) (g g' : Gen Map)
    (x : List (Nat × Lazy S) × List (Nat × Lazy S)) (π : List Nat), intoBonds axe b g = some (x, g') →
    (∀ e ∈ b, PlacedB P π e) → (∀ e ∈ x.1, PlacedB P π e) ∧ ∀ e ∈ x.2, PlacedB P π e
  | [], g, g', x, π, h, _ => by
    rw [intoBonds] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil⟩
  | (o, l) :: rest, g, g', x, π, h, hb => by
    rw [intoBonds] at h
    obtain ⟨⟨lh, lt⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨rh, rt⟩, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have q0 := hb _ List.mem_cons_self
    obtain ⟨L1, L2⟩ := placed_intoLoopL P axe l o g g1 _ _ h1 q0.2
    obtain ⟨R1, R2⟩ := placed_intoBonds P axe rest g1 g2 _ π h2 (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, L1⟩
      · exact R1 z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨q0.1, L2⟩
      · exact R2 z hz
end

mutual
/-- **`+from` keeps the places.** -/
theorem placed_fromL (P : Nat → Place) (axe : Nat) : ∀ (L L' : Lazy S) (π : List Nat), fromL axe L = some L' →
    PlacedL P π L → PlacedL P π L'
  | mk s f b, L', π, h, hP => by
    unfold fromL at h
    split at h
    · obtain ⟨s', _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact placed_ofSure P _
    · obtain ⟨hb, hf⟩ := placed_mk.mp hP
      obtain ⟨s', _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f', hf', h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      exact placed_mk.mpr ⟨placed_fromBonds P axe b b' π hb' hb, placed_fromForks P axe f f' π hf' hf⟩

theorem placed_fromForks (P : Nat → Place) (axe : Nat) : ∀ (f f' : List (ForkE S)) (π : List Nat),
    fromForks axe f = some f' → (∀ y ∈ f, PlacedF P π y) → ∀ y ∈ f', PlacedF P π y
  | [], f', π, h, _ => by
    simp only [fromForks, Option.some.injEq] at h
    subst h
    exact fun y hy => absurd hy List.not_mem_nil
  | ((oy, y), (on, n)) :: rest, f', π, h, hf => by
    simp only [fromForks] at h
    obtain ⟨y', hy', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n', hn', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have q0 := hf _ List.mem_cons_self
    have R := placed_fromForks P axe rest r π hr (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨q0.1, q0.2.1, placed_fromL P axe y y' _ hy' q0.2.2.1, placed_fromL P axe n n' _ hn' q0.2.2.2⟩
    · exact R z hz

theorem placed_fromBonds (P : Nat → Place) (axe : Nat) : ∀ (b b' : List (Nat × Lazy S)) (π : List Nat),
    fromBonds axe b = some b' → (∀ e ∈ b, PlacedB P π e) → ∀ e ∈ b', PlacedB P π e
  | [], b', π, h, _ => by
    simp only [fromBonds, Option.some.injEq] at h
    subst h
    exact fun y hy => absurd hy List.not_mem_nil
  | (o, l) :: rest, b', π, h, hb => by
    simp only [fromBonds] at h
    obtain ⟨l', hl', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have q0 := hb _ List.mem_cons_self
    have R := placed_fromBonds P axe rest r π hr (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨q0.1, placed_fromL P axe l l' _ hl' q0.2⟩
    · exact R z hz
end

#check @placesL
#check @PlacedL
#check @placed_mk
#check @nodup_of_placed
#check @entries_nodup_of_placed
#check @placed_copyLazyL
#check @nodup_copyLazyL
#check @placed_prune
#check @placed_splitLoop
#check @placed_intoLoopL
#check @placed_fromL

end Comp
end SkaModel
end Formalization
