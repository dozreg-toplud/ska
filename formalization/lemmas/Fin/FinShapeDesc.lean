import lemmas.Fin.FinShapeFree

/-!
# `+look-ord` over looks that lie under one another, taken DESCENDANTS FIRST (track FIN, Fable 5.2, run thirteen,
2026-12-22)

`FinShapeFree.lean` computes the fold of `+look-ord` for looks that part pairwise.  The finding of run thirteen
(report, section 68) is that the fold depends on the order when one look lies under another, and the repair chosen
by the author (through "main", 13:27) is that every fold over a look set takes the axes from the largest down.
Here the fold is computed for ANY list of looks in which no look comes after a look above it (`DescFirst`: a later
look parts from an earlier one or lies above it), whatever makes the list: so the statements hold of the round's
model whatever its exact text, once its list is shown to be `DescFirst`.

* `CellAt X a`: the shape has a cell at the axis, cells alone lead there.  `Above a b`: the axis `a` lies strictly
  above `b`.
* `sureLook_cell`: a look that arrives at a cell leaves the shape as it is.
* `cellAt_uni_path`, `cellAt_of_uni_path`: the cells of the union of a shape with the path to an axis where it is
  `%none`.
* **`lookFold_desc`**: the fold over a `DescFirst` list is the fold over a sublist `m` whose members part pairwise
  (so `lookFold_free` and the algebra of `FinShapeFree.lean` apply to `m`), and every look is in `m`, or lies above
  a member of `m`, or met a cell of the shape.  `lookFold_desc0`: from a shape that is `%none` at every look, the
  result is `uniOrd (PU m) X`.

NOT here (owed against the round's model): that the list of the model's `+looks` (the axes sorted from the largest
down) is `DescFirst`; it needs `Above a b → a < b`.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Lazy

/-- The shape has a cell at the axis, and cells alone lead there. -/
def CellAt : NeedOrd → Nat → Prop
  | NeedOrd.pair p q, a => if a ≤ 1 then True else if cap a = 2 then CellAt p (mas a) else CellAt q (mas a)
  | _, _ => False

/-- The axis `a` lies strictly above the axis `b`: the path to `b` has a cell at `a`. -/
def Above (a b : Nat) : Prop := CellAt (pathO b) a

/-- No look comes after a look above it: a later look parts from an earlier one, or lies above it. -/
def DescFirst (l : List Nat) : Prop := l.Pairwise (fun a b => Off a b ∨ Above b a)

theorem CellAt.ne {X : NeedOrd} {a : Nat} (h : CellAt X a) : X ≠ NeedOrd.none := by
  intro e; subst e; exact h

theorem cellAt_pair {p q : NeedOrd} {a : Nat} (h2 : 2 ≤ a) :
    CellAt (NeedOrd.pair p q) a ↔ (if cap a = 2 then CellAt p (mas a) else CellAt q (mas a)) := by
  simp only [CellAt]; rw [if_neg (by omega)]

theorem cellAt_pair_le {p q : NeedOrd} {a : Nat} (h1 : a ≤ 1) : CellAt (NeedOrd.pair p q) a := by
  simp only [CellAt]; rw [if_pos h1]; trivial

/-- A shape is not `%none` and a cell at one axis. -/
theorem noneAt_not_cell : ∀ (X : NeedOrd) (a : Nat), NoneAt X a → ¬ CellAt X a := by
  intro X
  induction X with
  | none => intro a _ h; exact h
  | this => intro a h; exact h.elim
  | both _ _ _ _ => intro a h; exact h.elim
  | lax _ _ _ _ => intro a h; exact h.elim
  | pair p q ihp ihq =>
    intro a h hc
    simp only [NoneAt] at h
    obtain ⟨h2, h⟩ := h
    rw [cellAt_pair h2] at hc
    by_cases e : cap a = 2
    · rw [if_pos e] at h hc; exact ihp _ h hc
    · rw [if_neg e] at h hc; exact ihq _ h hc

/-- **A look that arrives at a cell leaves the shape as it is.** -/
theorem sureLook_cell : ∀ (X : NeedOrd) (a : Nat), CellAt X a → sureLook a X = X := by
  intro X
  induction X with
  | none => intro a h; exact h.elim
  | this => intro a h; exact h.elim
  | both _ _ _ _ => intro a h; exact h.elim
  | lax _ _ _ _ => intro a h; exact h.elim
  | pair p q ihp ihq =>
    intro a h
    by_cases h1 : a ≤ 1
    · rw [sureLook, dif_pos h1, if_neg (by simp)]
    · have h2 : 2 ≤ a := by omega
      rw [cellAt_pair h2] at h
      rw [sureLook, dif_neg h1]
      simp only [ordHalves, ordRebuild]
      by_cases hc : cap a = 2
      · rw [if_pos hc] at h
        rw [if_pos hc, ihp _ h, cons_ne_l h.ne]
      · rw [if_neg hc] at h
        rw [if_neg hc, ihq _ h, cons_ne_r _ h.ne]

/-- The union of a shape with the path to an axis where it is `%none` is not `%none`. -/
theorem uni_path_ne : ∀ (X : NeedOrd) (a : Nat), NoneAt X a → uniOrd (pathO a) X ≠ NeedOrd.none := by
  intro X
  induction X with
  | none => intro a _; rw [uni_none_r]; exact pathO_ne a
  | this => intro a h; exact h.elim
  | both _ _ _ _ => intro a h; exact h.elim
  | lax _ _ _ _ => intro a h; exact h.elim
  | pair p q ihp ihq =>
    intro a h
    simp only [NoneAt] at h
    obtain ⟨h2, h⟩ := h
    show uniOrd (embO a NeedOrd.this) _ ≠ _
    rw [embO_step h2]
    by_cases hc : cap a = 2
    · rw [if_pos hc] at h
      rw [if_pos hc, uni_pair_pair' (fun x => pathO_ne _ x.1), uni_none_l, cons_ne_l (ihp _ h)]
      simp
    · rw [if_neg hc] at h
      rw [if_neg hc, uni_pair_pair' (fun x => pathO_ne _ x.2), uni_none_l, cons_ne_r _ (ihq _ h)]
      simp

/-- The path to an axis, one step down. -/
theorem cellAt_path {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    CellAt (pathO a) b ↔ ((cap a = 2 ↔ cap b = 2) ∧ CellAt (pathO (mas a)) (mas b)) := by
  show CellAt (embO a NeedOrd.this) b ↔ _
  rw [embO_step ha]
  by_cases hc : cap a = 2
  · rw [if_pos hc, cellAt_pair hb]
    by_cases hd : cap b = 2
    · rw [if_pos hd]; simp [hc, hd]
    · rw [if_neg hd]; simp [hc, hd, CellAt]
  · rw [if_neg hc, cellAt_pair hb]
    by_cases hd : cap b = 2
    · rw [if_pos hd]; simp [hc, hd, CellAt]
    · rw [if_neg hd]; simp [hc, hd]

/-- **The cells of a union with a path**: a cell of the shape stays, and the path brings its own. -/
theorem cellAt_uni_path : ∀ (X : NeedOrd) (a b : Nat), NoneAt X a →
    (CellAt X b ∨ CellAt (pathO a) b) → CellAt (uniOrd (pathO a) X) b := by
  intro X
  induction X with
  | none => intro a b _ h; rw [uni_none_r]; exact h.resolve_left (fun h => h.elim)
  | this => intro a b h; exact h.elim
  | both _ _ _ _ => intro a b h; exact h.elim
  | lax _ _ _ _ => intro a b h; exact h.elim
  | pair p q ihp ihq =>
    intro a b hN h
    have hN0 := hN
    simp only [NoneAt] at hN
    obtain ⟨ha, hN⟩ := hN
    by_cases h1 : b ≤ 1
    · cases hu : uniOrd (pathO a) (NeedOrd.pair p q) with
      | none => exact absurd hu (uni_path_ne _ a hN0)
      | pair u v => exact cellAt_pair_le h1
      | this => exact absurd hu (by
          show uniOrd (embO a NeedOrd.this) _ ≠ _
          rw [embO_step ha]
          by_cases hc : cap a = 2
          · rw [if_pos hc, uni_pair_pair' (fun x => pathO_ne _ x.1)]; unfold consOrd; split <;> simp
          · rw [if_neg hc, uni_pair_pair' (fun x => pathO_ne _ x.2)]; unfold consOrd; split <;> simp)
      | both _ _ => exact absurd hu (by
          show uniOrd (embO a NeedOrd.this) _ ≠ _
          rw [embO_step ha]
          by_cases hc : cap a = 2
          · rw [if_pos hc, uni_pair_pair' (fun x => pathO_ne _ x.1)]; unfold consOrd; split <;> simp
          · rw [if_neg hc, uni_pair_pair' (fun x => pathO_ne _ x.2)]; unfold consOrd; split <;> simp)
      | lax _ _ => exact absurd hu (by
          show uniOrd (embO a NeedOrd.this) _ ≠ _
          rw [embO_step ha]
          by_cases hc : cap a = 2
          · rw [if_pos hc, uni_pair_pair' (fun x => pathO_ne _ x.1)]; unfold consOrd; split <;> simp
          · rw [if_neg hc, uni_pair_pair' (fun x => pathO_ne _ x.2)]; unfold consOrd; split <;> simp)
    · have hb : 2 ≤ b := by omega
      rw [cellAt_pair hb, cellAt_path ha hb] at h
      show CellAt (uniOrd (embO a NeedOrd.this) _) b
      rw [embO_step ha]
      by_cases hc : cap a = 2
      · rw [if_pos hc] at hN
        rw [if_pos hc, uni_pair_pair' (fun x => pathO_ne _ x.1), uni_none_l, cons_ne_l (uni_path_ne _ _ hN),
          cellAt_pair hb]
        by_cases hd : cap b = 2
        · rw [if_pos hd] at h ⊢
          exact ihp _ _ hN (h.imp id (fun x => x.2))
        · rw [if_neg hd] at h ⊢
          rcases h with h | h
          · exact h
          · exact absurd (h.1.1 hc) hd
      · rw [if_neg hc] at hN
        rw [if_neg hc, uni_pair_pair' (fun x => pathO_ne _ x.2), uni_none_l, cons_ne_r _ (uni_path_ne _ _ hN),
          cellAt_pair hb]
        by_cases hd : cap b = 2
        · rw [if_pos hd] at h ⊢
          rcases h with h | h
          · exact h
          · exact absurd (h.1.2 hd) hc
        · rw [if_neg hd] at h ⊢
          exact ihq _ _ hN (h.imp id (fun x => x.2))

/-- **The cells of a union with a path, backward**: a cell of the union is one of the shape or one of the path. -/
theorem cellAt_of_uni_path : ∀ (X : NeedOrd) (a b : Nat), NoneAt X a →
    CellAt (uniOrd (pathO a) X) b → CellAt X b ∨ CellAt (pathO a) b := by
  intro X
  induction X with
  | none => intro a b _ h; rw [uni_none_r] at h; exact Or.inr h
  | this => intro a b h; exact h.elim
  | both _ _ _ _ => intro a b h; exact h.elim
  | lax _ _ _ _ => intro a b h; exact h.elim
  | pair p q ihp ihq =>
    intro a b hN h
    simp only [NoneAt] at hN
    obtain ⟨ha, hN⟩ := hN
    by_cases h1 : b ≤ 1
    · exact Or.inl (cellAt_pair_le h1)
    · have hb : 2 ≤ b := by omega
      rw [cellAt_pair hb, cellAt_path ha hb]
      change CellAt (uniOrd (embO a NeedOrd.this) _) b at h
      rw [embO_step ha] at h
      by_cases hc : cap a = 2
      · rw [if_pos hc] at hN
        rw [if_pos hc, uni_pair_pair' (fun x => pathO_ne _ x.1), uni_none_l, cons_ne_l (uni_path_ne _ _ hN),
          cellAt_pair hb] at h
        by_cases hd : cap b = 2
        · rw [if_pos hd] at h ⊢
          exact (ihp _ _ hN h).imp id (fun x => ⟨⟨fun _ => hd, fun _ => hc⟩, x⟩)
        · rw [if_neg hd] at h ⊢
          exact Or.inl h
      · rw [if_neg hc] at hN
        rw [if_neg hc, uni_pair_pair' (fun x => pathO_ne _ x.2), uni_none_l, cons_ne_r _ (uni_path_ne _ _ hN),
          cellAt_pair hb] at h
        by_cases hd : cap b = 2
        · rw [if_pos hd] at h ⊢
          exact Or.inl h
        · rw [if_neg hd] at h ⊢
          exact (ihq _ _ hN h).imp id (fun x => ⟨⟨fun e => absurd e hc, fun e => absurd e hd⟩, x⟩)

/-- **`+look-ord` over looks taken descendants first.**  From a shape that at every look is `%none` or a cell:
the fold is the fold over a sublist `m` of looks that part pairwise; a look that is not in `m` met a cell of the
shape, or lies above a member of `m`. -/
theorem lookFold_desc : ∀ (l : List Nat) (X : NeedOrd),
    (∀ a ∈ l, 2 ≤ a ∧ (NoneAt X a ∨ CellAt X a)) → DescFirst l →
    ∃ m : List Nat, m.Sublist l ∧ (∀ c ∈ m, ¬ CellAt X c) ∧ m.Pairwise Off ∧
      (∀ c ∈ l, c ∈ m ∨ CellAt X c ∨ ∃ b ∈ m, Above c b) ∧
      l.foldlM Comp.lookStep X = some (lkU m X) := by
  intro l
  induction l with
  | nil => intro X _ _; exact ⟨[], List.Sublist.refl _, by simp, List.Pairwise.nil, by simp, rfl⟩
  | cons a r ih =>
    intro X hX hD
    obtain ⟨ha2, haX⟩ := hX a (by simp)
    have hD' := List.pairwise_cons.1 hD
    rcases haX with hN | hC
    · have e : Comp.lookStep X a = some (uniOrd (pathO a) X) := by
        unfold Comp.lookStep
        rw [if_neg (by omega), if_neg (by omega), sureLook_free X a hN]
      have hX' : ∀ b ∈ r, 2 ≤ b ∧ (NoneAt (uniOrd (pathO a) X) b ∨ CellAt (uniOrd (pathO a) X) b) := by
        intro b hb
        obtain ⟨hb2, hbX⟩ := hX b (by simp [hb])
        refine ⟨hb2, ?_⟩
        rcases hD'.1 b hb with hO | hA
        · rcases hbX with h | h
          · exact Or.inl (noneAt_uni _ _ b hO h)
          · exact Or.inr (cellAt_uni_path X a b hN (Or.inl h))
        · exact Or.inr (cellAt_uni_path X a b hN (Or.inr hA))
      obtain ⟨m, hs, hm, hp, hc, hf⟩ := ih _ hX' hD'.2
      refine ⟨a :: m, List.cons_sublist_cons.2 hs, ?_, ?_, ?_, ?_⟩
      · intro c hc'
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact noneAt_not_cell X _ hN
        · exact fun h => hm c hc' (cellAt_uni_path X a c hN (Or.inl h))
      · refine List.pairwise_cons.2 ⟨fun c hc' => ?_, hp⟩
        rcases hD'.1 c (hs.subset hc') with hO | hA
        · exact hO
        · exact absurd (cellAt_uni_path X a c hN (Or.inr hA)) (hm c hc')
      · intro c hc'
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact Or.inl (by simp)
        · rcases hc c hc' with h | h | ⟨b, hb, h⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · rcases cellAt_of_uni_path X a c hN h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨a, by simp, h⟩)
          · exact Or.inr (Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩)
      · simp only [List.foldlM_cons]
        rw [e]
        exact hf
    · have e : Comp.lookStep X a = some X := by
        unfold Comp.lookStep
        rw [if_neg (by omega), if_neg (by omega), sureLook_cell X a hC]
      obtain ⟨m, hs, hm, hp, hc, hf⟩ := ih X (fun b hb => hX b (by simp [hb])) hD'.2
      refine ⟨m, List.Sublist.cons a hs, hm, hp, ?_, ?_⟩
      · intro c hc'
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact Or.inr (Or.inl hC)
        · exact hc c hc'
      · simp only [List.foldlM_cons]
        rw [e]
        exact hf

/-- **From a shape that is `%none` at every look**: the fold is the union with the paths of the members of `m`,
which part pairwise, and every look is a member of `m` or lies above one. -/
theorem lookFold_desc0 (l : List Nat) (X : NeedOrd) (hX : ∀ a ∈ l, 2 ≤ a ∧ NoneAt X a) (hD : DescFirst l) :
    ∃ m : List Nat, m.Sublist l ∧ m.Pairwise Off ∧ (∀ c ∈ l, c ∈ m ∨ ∃ b ∈ m, Above c b) ∧
      l.foldlM Comp.lookStep X = some (uniOrd (PU m) X) := by
  obtain ⟨m, hs, -, hp, hc, hf⟩ := lookFold_desc l X (fun a ha => ⟨(hX a ha).1, Or.inl (hX a ha).2⟩) hD
  refine ⟨m, hs, hp, fun c hc' => ?_, ?_⟩
  · rcases hc c hc' with h | h | h
    · exact Or.inl h
    · exact absurd h (noneAt_not_cell X c (hX c hc').2)
    · exact Or.inr h
  · rw [hf, lkU_eq (paths_allA hp (fun a ha => ha)).pieces]

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.sureLook_cell
#print axioms Formalization.SkaModel.RunSpec.Drv.lookFold_desc
#print axioms Formalization.SkaModel.RunSpec.Drv.lookFold_desc0
