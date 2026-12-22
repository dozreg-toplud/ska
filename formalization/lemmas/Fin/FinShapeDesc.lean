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

* `off_symm`, `above_irrefl`, `above_trans`, `off_not_above`; **`leaves_iff`**: the members of `m` are exactly the
  looks with no look under them, so `m` is fixed as a set by the looks, whatever the `DescFirst` order.
* (DC), the candidate clause of the walk for looks under one another (rows E15bZ, E15dZ, E14Z of the report,
  section 70): the looks of a soft piece are looks of its entry, CLOSED DOWNWARD in them.  `leaves_sub`: then a
  look of the piece with none of the piece under it has none of the entry under it; `leaves_sup`: the converse
  for a look the piece has.  So the members of the `m` of a piece are members of the `m` of its entry, which part
  pairwise, and `free_blk` (`FinShapeFree.lean`) is the algebra of the block once the pieces carry their `m`.

* **`desc_piece`**: a soft piece under (DC) asks `wOf` of its need with such an `m`, and has `PcLk`.
* **`desc_blk`**: the block: what the pieces ask with their looks unites to what the entry asks.
  `lookFold_leaves`: the entry asks the same union, for any list of its looks with none under them.
* **`blkLk_of_desc`, `lerf_rel_desc`** (after the merge of the round, on the tree's model where `lookOrd` folds
  over `looks`): the clause of the looks `BlkLk`, and with it the arm `+laze-lerf` against `+lerf`, from the
  relation by blocks, `LkSD` (shape side: a look is at a `%none` of the need), `LkQD` (run side: a need or looks,
  never both) and (DC) `LkDC`.  Looks under looks are allowed: `LkS` / `LkQ` of `FinShapeFree.lean` asked that
  they part.
* `above_lt`, `off_or_above`, **`descFirst_of_sorted`**: a list of axes in which every later one is the smaller
  number is `DescFirst`: what the round's `+looks` (the axes sorted from the largest down) gives.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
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

/-! ## The order of the axes: `Off` is symmetric, `Above` is a strict order, and the members of `m` are the looks
with no look under them -/

theorem noneAt_pair {p q : NeedOrd} {a : Nat} :
    NoneAt (NeedOrd.pair p q) a ↔ 2 ≤ a ∧ (if cap a = 2 then NoneAt p (mas a) else NoneAt q (mas a)) := by
  simp only [NoneAt]

/-- Two axes part, one step down. -/
theorem off_step {a b : Nat} (ha : 2 ≤ a) :
    Off a b ↔ 2 ≤ b ∧ ((cap a = 2 ↔ cap b = 2) → Off (mas a) (mas b)) := by
  show NoneAt (embO a NeedOrd.this) b ↔ _
  rw [embO_step ha]
  by_cases hc : cap a = 2
  · rw [if_pos hc, noneAt_pair]
    by_cases hd : cap b = 2
    · rw [if_pos hd]; simp [hc, hd, Off]
    · rw [if_neg hd]; simp [hc, hd, NoneAt]
  · rw [if_neg hc, noneAt_pair]
    by_cases hd : cap b = 2
    · rw [if_pos hd]; simp [hc, hd, NoneAt]
    · rw [if_neg hd]; simp [hc, hd, Off]

theorem off_ge {a b : Nat} (h : Off a b) : 2 ≤ a := by
  by_cases h1 : a ≤ 1
  · have e : pathO a = NeedOrd.this := embO_le h1 _
    unfold Off at h; rw [e] at h; exact h.elim
  · omega

/-- **Parting is symmetric.** -/
theorem off_symm : ∀ (a b : Nat), Off a b → Off b a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    have ha := off_ge h
    obtain ⟨hb, h'⟩ := (off_step ha).1 h
    exact (off_step hb).2 ⟨ha, fun e => ih _ (mas_lt a ha) _ (h' e.symm)⟩

theorem above_ge {a b : Nat} (h : Above a b) : 2 ≤ b := by
  by_cases h1 : b ≤ 1
  · have e : pathO b = NeedOrd.this := embO_le h1 _
    unfold Above at h; rw [e] at h; exact h.elim
  · omega

theorem above_of_le {a b : Nat} (h1 : a ≤ 1) (hb : 2 ≤ b) : Above a b := by
  show CellAt (embO b NeedOrd.this) a
  rw [embO_step hb]
  split <;> exact cellAt_pair_le h1

/-- No axis lies above itself. -/
theorem above_irrefl : ∀ (a : Nat), ¬ Above a a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    have ha := above_ge h
    exact ih _ (mas_lt a ha) ((cellAt_path ha ha).1 h).2

/-- **Lying above is transitive.** -/
theorem above_trans : ∀ (d c b : Nat), Above c b → Above b d → Above c d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro c b h1 h2
    have hd := above_ge h2
    have hb := above_ge h1
    by_cases hc1 : c ≤ 1
    · exact above_of_le hc1 hd
    · have hc : 2 ≤ c := by omega
      obtain ⟨e1, r1⟩ := (cellAt_path hb hc).1 h1
      obtain ⟨e2, r2⟩ := (cellAt_path hd hb).1 h2
      exact (cellAt_path hd hc).2 ⟨e2.trans e1, ih _ (mas_lt d hd) _ _ r1 r2⟩

/-- Axes that part do not lie above one another. -/
theorem off_not_above {a b : Nat} (h : Off a b) : ¬ Above b a ∧ ¬ Above a b :=
  ⟨noneAt_not_cell _ _ h, noneAt_not_cell _ _ (off_symm _ _ h)⟩

theorem pw_symm_mem {α : Type} {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons x r ih =>
    intro hp a ha b hb hab
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 ha with ea | ha'
    · rcases List.mem_cons.1 hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hab
      · rw [ea]; exact h1 b hb'
    · rcases List.mem_cons.1 hb with eb | hb'
      · rw [eb]; exact hsym _ _ (h1 a ha')
      · exact ih h2 a ha' b hb' hab

/-- In a list whose members part pairwise none lies above another. -/
theorem pw_off_not_above {m : List Nat} (hp : m.Pairwise Off) {a b : Nat} (ha : a ∈ m) (hb : b ∈ m) :
    ¬ Above a b := by
  by_cases e : a = b
  · subst e; exact above_irrefl a
  · exact (off_not_above (pw_symm_mem off_symm hp a ha b hb e)).2

/-- **The members of `m` are the looks with no look under them**: a sublist whose members part pairwise and
that every look is in or above. -/
theorem leaves_iff {l m : List Nat} (hs : ∀ c ∈ m, c ∈ l) (hp : m.Pairwise Off)
    (hc : ∀ c ∈ l, c ∈ m ∨ ∃ b ∈ m, Above c b) (c : Nat) :
    c ∈ m ↔ c ∈ l ∧ ∀ b ∈ l, ¬ Above c b := by
  constructor
  · intro hcm
    refine ⟨hs c hcm, fun b hb hab => ?_⟩
    rcases hc b hb with h | ⟨d, hd, h⟩
    · exact pw_off_not_above hp hcm h hab
    · exact pw_off_not_above hp hcm hd (above_trans _ _ _ hab h)
  · rintro ⟨hcl, hn⟩
    rcases hc c hcl with h | ⟨b, hb, h⟩
    · exact h
    · exact absurd h (hn b (hs b hb))

/-- **(DC): a piece whose looks are closed downward in the looks of its entry.**  The looks of the piece with no
look of the piece under them are looks of the entry with no look of the entry under them. -/
theorem leaves_sub {Le Lx : List Nat} (hsub : ∀ c ∈ Lx, c ∈ Le)
    (hDC : ∀ u ∈ Lx, ∀ w ∈ Le, Above u w → w ∈ Lx) (c : Nat)
    (h : c ∈ Lx ∧ ∀ b ∈ Lx, ¬ Above c b) : c ∈ Le ∧ ∀ b ∈ Le, ¬ Above c b :=
  ⟨hsub c h.1, fun b hb hab => h.2 b (hDC c h.1 b hb hab) hab⟩

/-- A look of the entry with no look of the entry under it, that a piece has, is one with no look of the piece
under it. -/
theorem leaves_sup {Le Lx : List Nat} (hsub : ∀ c ∈ Lx, c ∈ Le) (c : Nat)
    (h : c ∈ Le ∧ ∀ b ∈ Le, ¬ Above c b) (hx : c ∈ Lx) : c ∈ Lx ∧ ∀ b ∈ Lx, ¬ Above c b :=
  ⟨hx, fun b hb => h.2 b (hsub b hb)⟩

/-! ## A list of axes from the largest down is `DescFirst` -/

theorem ax_cap_four {a : Nat} (h : 4 ≤ a) : cap a = cap (a / 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [cap]

theorem ax_mas_four {a : Nat} (h : 4 ≤ a) : mas a = a % 2 + mas (a / 2) * 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [mas]

theorem ax_mas_small {a : Nat} (h : a = 2 ∨ a = 3) : mas a = 1 := by
  rcases h with rfl | rfl <;> simp [mas]

theorem ax_mas_pos : ∀ (a : Nat), 2 ≤ a → 1 ≤ mas a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    by_cases h4 : 4 ≤ a
    · rw [ax_mas_four h4]; have := ih (a / 2) (by omega) (by omega); omega
    · rw [ax_mas_small (by omega)]; omega

theorem ax_mas_ge2 {a : Nat} (h : 4 ≤ a) : 2 ≤ mas a := by
  rw [ax_mas_four h]; have := ax_mas_pos (a / 2) (by omega); omega

theorem ax_cap_23 : ∀ (a : Nat), 2 ≤ a → cap a = 2 ∨ cap a = 3 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | h4
    · simp [cap]
    · simp [cap]
    · rw [ax_cap_four h4]; exact ih (a / 2) (by omega) (by omega)

theorem ax_cap_small {a : Nat} (h : a = 2 ∨ a = 3) : cap a = a := by
  rcases h with rfl | rfl <;> simp [cap]

/-- An axis of two or more is fixed by its `+cap` and its `+mas`. -/
theorem ax_inj : ∀ (a b : Nat), 2 ≤ a → 2 ≤ b → (cap a = 2 ↔ cap b = 2) → mas a = mas b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hc hm
    by_cases h4 : 4 ≤ a
    · by_cases h4' : 4 ≤ b
      · rw [ax_mas_four h4, ax_mas_four h4'] at hm
        rw [ax_cap_four h4, ax_cap_four h4'] at hc
        have e2 : mas (a / 2) = mas (b / 2) := by omega
        have := ih (a / 2) (by omega) (b / 2) (by omega) (by omega) hc e2
        omega
      · have := ax_mas_ge2 h4; rw [ax_mas_small (by omega : b = 2 ∨ b = 3)] at hm; omega
    · by_cases h4' : 4 ≤ b
      · have := ax_mas_ge2 h4'; rw [ax_mas_small (by omega : a = 2 ∨ a = 3)] at hm; omega
      · rw [ax_cap_small (by omega), ax_cap_small (by omega)] at hc
        omega

/-- Under the same `+cap`, the order of two axes is the order of their `+mas`. -/
theorem ax_lt : ∀ (a b : Nat), 2 ≤ a → 2 ≤ b → (cap a = 2 ↔ cap b = 2) → mas a < mas b → a < b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hc hm
    by_cases h4' : 4 ≤ b
    · by_cases h4 : 4 ≤ a
      · rw [ax_mas_four h4, ax_mas_four h4'] at hm
        rw [ax_cap_four h4, ax_cap_four h4'] at hc
        by_cases e : mas (a / 2) = mas (b / 2)
        · have := ax_inj (a / 2) (b / 2) (by omega) (by omega) hc e
          omega
        · have := ih (a / 2) (by omega) (b / 2) (by omega) (by omega) hc (by omega)
          omega
      · omega
    · rw [ax_mas_small (by omega : b = 2 ∨ b = 3)] at hm
      have := ax_mas_pos a ha
      omega

/-- **An axis that lies above another is the smaller number.** -/
theorem above_lt : ∀ (b a : Nat), Above a b → a < b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a h
    have hb := above_ge h
    by_cases h1 : a ≤ 1
    · omega
    · have ha : 2 ≤ a := by omega
      obtain ⟨e, r⟩ := (cellAt_path hb ha).1 h
      exact ax_lt a b ha hb e.symm (ih _ (mas_lt b hb) _ r)

/-- **Two axes part, or one lies above the other.** -/
theorem off_or_above : ∀ (a b : Nat), 1 ≤ a → 1 ≤ b → a ≠ b → Off a b ∨ Above b a ∨ Above a b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha1 hb1 hne
    by_cases ha : 2 ≤ a
    · by_cases hb : 2 ≤ b
      · by_cases e : (cap a = 2 ↔ cap b = 2)
        · have hm : mas a ≠ mas b := fun hm => hne (ax_inj a b ha hb e hm)
          rcases ih _ (mas_lt a ha) (mas b) (ax_mas_pos a ha) (ax_mas_pos b hb) hm with h | h | h
          · exact Or.inl ((off_step ha).2 ⟨hb, fun _ => h⟩)
          · exact Or.inr (Or.inl ((cellAt_path ha hb).2 ⟨e, h⟩))
          · exact Or.inr (Or.inr ((cellAt_path hb ha).2 ⟨e.symm, h⟩))
        · exact Or.inl ((off_step ha).2 ⟨hb, fun e' => absurd e' e⟩)
      · exact Or.inr (Or.inl (above_of_le (by omega) ha))
    · exact Or.inr (Or.inr (above_of_le (by omega) (by omega)))

/-- **A list of axes from the largest down is `DescFirst`**: what the round's `+looks` gives. -/
theorem descFirst_of_sorted {l : List Nat} (h1 : ∀ a ∈ l, 1 ≤ a) (hs : l.Pairwise (fun a b => b < a)) :
    DescFirst l := by
  unfold DescFirst
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a r ih =>
    obtain ⟨hr, hs'⟩ := List.pairwise_cons.1 hs
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, ih (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) hs'⟩
    have hlt := hr b hb
    rcases off_or_above a b (h1 a (by simp)) (h1 b (List.mem_cons_of_mem _ hb)) (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have := above_lt _ _ h; omega

/-! ## A soft piece under (DC) -/

/-- **A soft piece whose looks are closed downward in the looks of its entry.**  The piece has a need or looks,
never both; its looks are taken descendants first.  Then what it asks with its looks is `wOf` of the need with
a list `m` of looks that part pairwise (so `PcLk`, the clause that `free_blk` takes), `m` is the looks of the
piece with no look of the piece under them, and each is a look of the entry with no look of the entry under it. -/
theorem desc_piece {Le : List Nat} {X : NeedOrd} {L : List Nat} (hX : X = NeedOrd.none ∨ L = [])
    (h2 : ∀ a ∈ L, 2 ≤ a) (hD : DescFirst L) (hsub : ∀ c ∈ L, c ∈ Le)
    (hDC : ∀ u ∈ L, ∀ w ∈ Le, Above u w → w ∈ L) :
    ∃ m : List Nat, PcLk (X, m) ∧ (∀ c, c ∈ m ↔ c ∈ L ∧ ∀ b ∈ L, ¬ Above c b) ∧
      (∀ c ∈ m, c ∈ Le ∧ ∀ b ∈ Le, ¬ Above c b) ∧ L.foldlM Comp.lookStep X = some (wOf (X, m)) := by
  have hN : ∀ a ∈ L, 2 ≤ a ∧ NoneAt X a := by
    intro a ha
    rcases hX with rfl | rfl
    · exact ⟨h2 a ha, trivial⟩
    · cases ha
  obtain ⟨m, hs, -, hp, hc, hf⟩ := lookFold_desc L X (fun a ha => ⟨(hN a ha).1, Or.inl (hN a ha).2⟩) hD
  have hc' : ∀ c ∈ L, c ∈ m ∨ ∃ b ∈ m, Above c b := by
    intro c hcL
    rcases hc c hcL with h | h | h
    · exact Or.inl h
    · exact absurd h (noneAt_not_cell X c (hN c hcL).2)
    · exact Or.inr h
  have hiff := leaves_iff (fun c hcm => hs.subset hcm) hp hc'
  refine ⟨m, ⟨?_, hp⟩, hiff, fun c hcm => leaves_sub hsub hDC c ((hiff c).1 hcm), hf⟩
  rcases hX with h | h
  · exact Or.inl h
  · subst h
    exact Or.inr (List.eq_nil_of_subset_nil (fun c hcm => hs.subset hcm))

/-- **A soft block under (DC), by lists.**  `me`: the looks of the entry with no look of the entry under them;
`mOf i`: those of the piece `i` (as `desc_piece` gives them).  Every look of the entry is a look of a piece, and
the union of the needs is `%none` at the members of `me`: what the pieces ask with their looks agrees pairwise
and unites to the union of the needs with the paths of `me`, which is what the entry asks (`lookFold_desc0`). -/
theorem desc_blk {Le me : List Nat} (hme : me.Pairwise Off)
    (hmeI : ∀ c, c ∈ me ↔ c ∈ Le ∧ ∀ b ∈ Le, ¬ Above c b)
    (items : List (NeedOrd × List Nat)) (mOf : NeedOrd × List Nat → List Nat)
    (hP : Pieces (items.map Prod.fst))
    (hm : ∀ i ∈ items, PcLk (i.1, mOf i) ∧ (∀ c, c ∈ mOf i ↔ c ∈ i.2 ∧ ∀ b ∈ i.2, ¬ Above c b) ∧
      (∀ c ∈ mOf i, c ∈ Le ∧ ∀ b ∈ Le, ¬ Above c b))
    (hsub : ∀ i ∈ items, ∀ c ∈ i.2, c ∈ Le) (hcov : ∀ c ∈ Le, ∃ i ∈ items, c ∈ i.2)
    (hN : ∀ a ∈ me, NoneAt (blkU (items.map Prod.fst)) a) :
    PiecesA (items.map fun i => wOf (i.1, mOf i)) ∧
      blkU (items.map fun i => wOf (i.1, mOf i)) = uniOrd (PU me) (blkU (items.map Prod.fst)) := by
  have e1 : (items.map fun i => (i.1, mOf i)).map Prod.fst = items.map Prod.fst := by
    rw [List.map_map]; rfl
  have e2 : (items.map fun i => (i.1, mOf i)).map wOf = items.map fun i => wOf (i.1, mOf i) := by
    rw [List.map_map]; rfl
  have hmem : ∀ c, c ∈ (items.map fun i => (i.1, mOf i)).flatMap Prod.snd ↔ c ∈ me := by
    intro c
    constructor
    · intro h
      obtain ⟨i', hi', hc⟩ := List.mem_flatMap.1 h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
      exact (hmeI c).2 ((hm i hi).2.2 c hc)
    · intro h
      obtain ⟨hcL, hleaf⟩ := (hmeI c).1 h
      obtain ⟨i, hi, hci⟩ := hcov c hcL
      exact List.mem_flatMap.2 ⟨(i.1, mOf i), List.mem_map.2 ⟨i, hi, rfl⟩,
        ((hm i hi).2.1 c).2 ⟨hci, fun b hb => hleaf b (hsub i hi b hb)⟩⟩
  obtain ⟨hA, hE⟩ := free_blk hme (items.map fun i => (i.1, mOf i)) (by rw [e1]; exact hP)
    (fun i' hi' => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'; exact (hm i hi).1)
    (fun i' hi' a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
      exact (hmeI a).2 ((hm i hi).2.2 a ha))
    (by rw [e1]; exact hN)
  rw [e2] at hA hE
  rw [e1] at hE
  refine ⟨hA, ?_⟩
  rw [hE]
  have hall : AllA (((items.map fun i => (i.1, mOf i)).flatMap Prod.snd).map pathO ++ me.map pathO) := by
    rw [← List.map_append]
    exact paths_allA hme (fun a ha => by
      rcases List.mem_append.1 ha with h | h
      · exact (hmem a).1 h
      · exact h)
  have hpu : PU ((items.map fun i => (i.1, mOf i)).flatMap Prod.snd) = PU me := by
    unfold PU
    refine blkA_ext hall (fun x => ?_)
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨a, (hmem a).1 ha, rfl⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨a, (hmem a).2 ha, rfl⟩
  rw [hpu]

/-- **What the entry asks**: from a shape `%none` at every look, the fold over a `DescFirst` list is the union
with the paths of ANY list `me` of the looks with no look under them (whose members part pairwise): the right
side of `desc_blk`. -/
theorem lookFold_leaves {l me : List Nat} {X : NeedOrd} (hX : ∀ a ∈ l, 2 ≤ a ∧ NoneAt X a) (hD : DescFirst l)
    (hme : me.Pairwise Off) (hmeI : ∀ c, c ∈ me ↔ c ∈ l ∧ ∀ b ∈ l, ¬ Above c b) :
    l.foldlM Comp.lookStep X = some (uniOrd (PU me) X) := by
  obtain ⟨m, hs, hp, hc, hf⟩ := lookFold_desc0 l X hX hD
  have hiff := leaves_iff (fun c hcm => hs.subset hcm) hp hc
  have hmm : ∀ c, c ∈ m ↔ c ∈ me := fun c => (hiff c).trans (hmeI c).symm
  have hall : AllA (m.map pathO ++ me.map pathO) := by
    rw [← List.map_append]
    exact paths_allA hme (fun a ha => by
      rcases List.mem_append.1 ha with h | h
      · exact (hmm a).1 h
      · exact h)
  have hpu : PU m = PU me := by
    unfold PU
    refine blkA_ext hall (fun x => ?_)
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨a, (hmm a).1 ha, rfl⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨a, (hmm a).2 ha, rfl⟩
  rw [hf, hpu]

/-! ## The clause of the looks on the model of the round (`lookOrd` folds over `looks`), looks under looks
allowed -/

/-- **The clause of the side of `+run-shape`** at a soft entry: every look is at an axis not 0 or 1 where the
need of the entry is `%none`.  (No parting of the looks: `LkS` of `FinShapeFree.lean` without its second half.) -/
def LkSD (e : LazeEnt LS) : Prop := ∀ a ∈ looks e.sure.lok, 2 ≤ a ∧ NoneAt e.sure.ned a

/-- **The clause of the side of `+run`** at a soft piece: a need or looks, never both. -/
def LkQD (x : LazyEnt LS) : Prop := needToOrd x.sure.ned = NeedOrd.none ∨ looks x.sure.lok = []

/-- **(DC)**: the looks of the piece are closed downward in the looks of the entry: a look of the entry under a
look of the piece is a look of the piece (rows E15bZ, E15dZ, E14Z). -/
def LkDC (e : LazeEnt LS) (x : LazyEnt LS) : Prop :=
  ∀ u ∈ looks x.sure.lok, ∀ w ∈ looks e.sure.lok, Above u w → w ∈ looks x.sure.lok

theorem choose_on {α β : Type} [Inhabited β] {P : α → β → Prop} (l : List α) (h : ∀ i ∈ l, ∃ m, P i m) :
    ∃ f : α → β, ∀ i ∈ l, P i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ m, P i m then Classical.choose hi else default, fun i hi => ?_⟩
  have hex := h i hi
  show P i (if hi : ∃ m, P i m then Classical.choose hi else default)
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem looks_descFirst {lok : LS} (h2 : ∀ a ∈ looks lok, 2 ≤ a) : DescFirst (looks lok) :=
  descFirst_of_sorted (fun a ha => by have := h2 a ha; omega) (looks_desc lok)

set_option maxHeartbeats 800000 in
/-- **The clause of the looks follows from the relation by blocks, the clauses of the two sides and (DC)**, on
the model of the round: the looks of an entry may lie under one another.  The piece of a soft entry is found as
in `BlkE`: its soft label is of the call `c` that the renaming `ρ.ms` gives the entry. -/
theorem blkLk_of_desc {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (h : BlkE sofs sofp ρ A B) : (∀ e ∈ A, sofsHas sofs e.o = true → LkSD e) →
    (∀ x ∈ B, (HoonMap.get sofp x.o).isSome = true → LkQD x) →
    (∀ e ∈ A, ∀ x ∈ B, ∀ p, sofsHas sofs e.o = true → HoonMap.get sofp x.o = some p → ρ.ms e.o p.o →
      LkDC e x) → BlkLk sofs sofp A B := by
  induction h with
  | nil => intro _ _ _; exact BlkLk.nil
  | one e x h1 h2 h3 h4 h5 h6 _ ih =>
    intro hA hB hC
    refine BlkLk.one e x h1 h2 ?_ (ih (fun e' he' => hA e' (List.mem_cons_of_mem _ he'))
      (fun x' hx' => hB x' (List.mem_cons_of_mem _ hx'))
      (fun e' he' x' hx' => hC e' (List.mem_cons_of_mem _ he') x' (List.mem_cons_of_mem _ hx')))
    unfold lookOrd looks
    rw [h5, toList_ext h6]
  | soft e blk c h1 hne h3 hall hp hu hl0 _ ih =>
    intro hA hB hC
    have hl : ∀ y, y ∈ looks e.sure.lok ↔ ∃ x ∈ blk, y ∈ looks x.sure.lok := fun y => by
      simp only [mem_looks]; exact hl0 y
    have hS1 := hA e (List.mem_cons_self ..) h1
    have hDe : DescFirst (looks e.sure.lok) := looks_descFirst fun a ha => (hS1 a ha).1
    obtain ⟨me, hms, hmp, hmc, hmf'⟩ := lookFold_desc0 (looks e.sure.lok) e.sure.ned hS1 hDe
    have hmeI := leaves_iff (fun c hcm => hms.subset hcm) hmp hmc
    let item : LazyEnt LS → NeedOrd × List Nat := fun x => (needToOrd x.sure.ned, looks x.sure.lok)
    have hmf : (blk.map item).map Prod.fst = blk.map fun x => needToOrd x.sure.ned := by
      rw [List.map_map]; rfl
    have hQ : ∀ x ∈ blk, LkQD x := fun x hx => hB x (List.mem_append_left _ hx) (by
      obtain ⟨⟨p, hp', _⟩, _⟩ := hall x hx; rw [hp']; rfl)
    have hSub : ∀ i ∈ blk.map item, ∀ a ∈ i.2, a ∈ looks e.sure.lok := fun i hi a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi; exact (hl a).2 ⟨x, hx, ha⟩
    have hex : ∀ i ∈ blk.map item, ∃ m : List Nat, PcLk (i.1, m) ∧
        (∀ c, c ∈ m ↔ c ∈ i.2 ∧ ∀ b ∈ i.2, ¬ Above c b) ∧
        (∀ c ∈ m, c ∈ looks e.sure.lok ∧ ∀ b ∈ looks e.sure.lok, ¬ Above c b) ∧
        i.2.foldlM Comp.lookStep i.1 = some (wOf (i.1, m)) := fun i hi => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      have h2x : ∀ a ∈ looks x.sure.lok, 2 ≤ a := fun a ha => (hS1 a ((hl a).2 ⟨x, hx, ha⟩)).1
      obtain ⟨⟨p, hp', hpo⟩, _⟩ := hall x hx
      exact desc_piece (hQ x hx) h2x (looks_descFirst h2x) (hSub _ hi)
        (hC e (List.mem_cons_self ..) x (List.mem_append_left _ hx) p h1 hp' (hpo ▸ h3))
    obtain ⟨mOf, hm⟩ := choose_on (blk.map item) hex
    have hN : ∀ a ∈ me, NoneAt (blkU ((blk.map item).map Prod.fst)) a := by
      rw [hmf, ← hu]; exact fun a ha => (hS1 a (hms.subset ha)).2
    obtain ⟨hW, eW⟩ := desc_blk hmp hmeI (blk.map item) mOf (by rw [hmf]; exact hp)
      (fun i hi => ⟨(hm i hi).1, (hm i hi).2.1, (hm i hi).2.2.1⟩) hSub
      (fun c hc => by
        obtain ⟨x, hx, hcx⟩ := (hl c).1 hc
        exact ⟨item x, List.mem_map.2 ⟨x, hx, rfl⟩, hcx⟩) hN
    rw [hmf, ← hu] at eW
    have hws : ((blk.map item).map fun i => wOf (i.1, mOf i)) =
        blk.map fun x => wOf (needToOrd x.sure.ned, mOf (item x)) := by rw [List.map_map]; rfl
    rw [hws] at hW eW
    refine BlkLk.soft e blk _ h1 (fun x hx => (hall x hx).1.imp fun p hp => hp.1) ?_ hW ?_
      (ih (fun e' he' => hA e' (List.mem_cons_of_mem _ he')) (fun x' hx' => hB x' (List.mem_append_right _ hx'))
        (fun e' he' x' hx' => hC e' (List.mem_cons_of_mem _ he') x' (List.mem_append_right _ hx')))
    · refine F2_map _ blk fun x hx => ?_
      unfold lookOrd
      exact (hm (item x) (List.mem_map.2 ⟨x, hx, rfl⟩)).2.2.2
    · unfold lookOrd
      rw [hmf', eW]

/-- **The arm `+laze-lerf` against `+lerf` on the model of the round**, from the relation by blocks, the clauses
of the two sides and (DC): no premise on the looks beside them, and looks under looks allowed. -/
theorem lerf_rel_desc {sofs : LS} {ρ : Rens} {l : Laze LS} {nex : NextL LS} {q r : Nomm} {st st' : GenSf TM}
    {res : Option (NextL LS)} (hR : RelB sofs st.sofp ρ l nex.laz) (hN : NormO l.sure.ned)
    (hS : ∀ e ∈ l.ents, sofsHas sofs e.o = true → LkSD e)
    (hQ : ∀ x ∈ nex.laz.ents, (HoonMap.get st.sofp x.o).isSome = true → LkQD x)
    (hC : ∀ e ∈ l.ents, ∀ x ∈ nex.laz.ents, ∀ p, sofsHas sofs e.o = true →
      HoonMap.get st.sofp x.o = some p → ρ.ms e.o p.o → LkDC e x)
    (hrun : lerfS nex q r st = some (res, st')) :
    ∃ res', lazeLerf sofs l q r = some res' ∧
      ((res = Option.none ∧ res' = Option.none ∧ st' = st) ∨
       ∃ nx l', res = some nx ∧ res' = some l' ∧ RelB sofs st'.sofp ρ l' nx.laz ∧ l'.ents = [] ∧
         nx.laz.ents = []) :=
  lerf_rel_lk hR hN (blkLk_of_desc hR.ents hS hQ hC) hrun

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.sureLook_cell
#print axioms Formalization.SkaModel.RunSpec.Drv.lookFold_desc
#print axioms Formalization.SkaModel.RunSpec.Drv.lookFold_desc0
#print axioms Formalization.SkaModel.RunSpec.Drv.off_symm
#print axioms Formalization.SkaModel.RunSpec.Drv.above_trans
#print axioms Formalization.SkaModel.RunSpec.Drv.leaves_iff
#print axioms Formalization.SkaModel.RunSpec.Drv.descFirst_of_sorted
#print axioms Formalization.SkaModel.RunSpec.Drv.desc_piece
#print axioms Formalization.SkaModel.RunSpec.Drv.desc_blk
#print axioms Formalization.SkaModel.RunSpec.Drv.lookFold_leaves
#print axioms Formalization.SkaModel.RunSpec.Drv.blkLk_of_desc
#print axioms Formalization.SkaModel.RunSpec.Drv.lerf_rel_desc
