import lemmas.Fin.FinShapeLook

/-!
# The looks of a soft entry that are FREE: the clause of the looks from a clause of each side (track FIN, Fable
5.2, run thirteen, 2026-12-22)

Run twelve left the clause of the looks `BlkLk` (`FinShapeLook.lean`) as a premise of the arm `+lerf`: the
relation by blocks does not carry it.  Rows E14, E15 (run thirteen) say what holds on each side by itself:

* on the side of `+run-shape`: every look of a soft entry of a `laze` is an axis where the need of the entry is
  `%none`, with cells alone on the way (`NoneAt`), and the looks of one entry part pairwise (`Off`: none is
  above another);
* on the side of `+run`: a soft piece has a need or looks, never both (the looks of the noun that `+soft-into`
  edits go to a piece of their own, of node 0), and its looks part pairwise.

From the two, and the relation by blocks, the clause of the looks follows (`blkLk_of_free`), so the arm `+lerf`
has no premise beside them (`lerf_rel_free`).  Where the looks of an entry do NOT part pairwise (an edit under
an axis that an earlier edit of the same soft entry looked at) the two readings of `+lerf` differ between the
sides: FINDING of the row E15 (hand nomms), section 68 of the report.

Here: the algebra.  `sureLook_free`: a look at an axis where the shape is `%none` is the union with the path to
the axis; `noneAt_uni`; `lookOrd_free`: `+look-ord` of free looks that part is a union; the unions of lists of
pieces that agree (`blkA_mem`, `blkA_sub`, `blkA_ext`).
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- The shape is `%none` at the axis, and cells alone lead there. -/
def NoneAt : NeedOrd → Nat → Prop
  | NeedOrd.none, _ => True
  | NeedOrd.pair p q, a => 2 ≤ a ∧ (if cap a = 2 then NoneAt p (mas a) else NoneAt q (mas a))
  | _, _ => False

/-- The path to an axis: what a look at it asks of a noun nothing else is asked of. -/
abbrev pathO (a : Nat) : NeedOrd := embO a NeedOrd.this

/-- Two axes part: the second is not the first, not above it and not under it. -/
def Off (a b : Nat) : Prop := NoneAt (pathO a) b

theorem pathO_ne (a : Nat) : pathO a ≠ NeedOrd.none := embO_ne (by simp) a

theorem pathO_pc (a : Nat) : Pc (pathO a) := embO_pc (x := NeedOrd.this) (by simp) (by simp [Pc]) a

theorem cons_ne_l {a : NeedOrd} (h : a ≠ NeedOrd.none) (b : NeedOrd) : consOrd a b = NeedOrd.pair a b := by
  unfold consOrd; rw [if_neg (fun x => h x.1)]

theorem cons_ne_r (a : NeedOrd) {b : NeedOrd} (h : b ≠ NeedOrd.none) : consOrd a b = NeedOrd.pair a b := by
  unfold consOrd; rw [if_neg (fun x => h x.2)]

/-- A look into a shape that is `%none`: the path to the axis. -/
theorem sureLook_none : ∀ (a : Nat), sureLook a NeedOrd.none = pathO a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [sureLook, dif_pos h1, if_pos rfl]; exact (embO_le h1 _).symm
    · have h2 : 2 ≤ a := by omega
      rw [sureLook, dif_neg h1]
      show ordRebuild NeedOrd.none _ = _
      simp only [ordHalves, ordRebuild]
      rw [ih _ (mas_lt a h2)]
      show _ = embO a NeedOrd.this
      rw [embO_step h2]
      by_cases hc : cap a = 2
      · rw [if_pos hc, if_pos hc, cons_ne_l (pathO_ne _)]
      · rw [if_neg hc, if_neg hc, cons_ne_r _ (pathO_ne _)]

/-- **A look at an axis where the shape is `%none` is the union with the path to the axis.** -/
theorem sureLook_free : ∀ (X : NeedOrd) (a : Nat), NoneAt X a → sureLook a X = uniOrd (pathO a) X := by
  intro X
  induction X with
  | none => intro a _; rw [sureLook_none, uni_none_r]
  | this => intro a h; exact h.elim
  | both _ _ _ _ => intro a h; exact h.elim
  | lax _ _ _ _ => intro a h; exact h.elim
  | pair p q ihp ihq =>
    intro a h
    simp only [NoneAt] at h
    obtain ⟨h2, h⟩ := h
    rw [sureLook, dif_neg (by omega)]
    simp only [ordHalves, ordRebuild]
    show _ = uniOrd (embO a NeedOrd.this) _
    rw [embO_step h2]
    by_cases hc : cap a = 2
    · rw [if_pos hc] at h
      rw [if_pos hc, if_pos hc, ihp _ h, uni_pair_pair' (fun x => pathO_ne _ x.1), uni_none_l]
    · rw [if_neg hc] at h
      rw [if_neg hc, if_neg hc, ihq _ h, uni_pair_pair' (fun x => pathO_ne _ x.2), uni_none_l]

/-- Two shapes `%none` at an axis: their union is. -/
theorem noneAt_uni : ∀ (X Y : NeedOrd) (a : Nat), NoneAt X a → NoneAt Y a → NoneAt (uniOrd X Y) a := by
  intro X
  induction X with
  | none => intro Y a _ h; rw [uni_none_l]; exact h
  | this => intro Y a h; exact h.elim
  | both _ _ _ _ => intro Y a h; exact h.elim
  | lax _ _ _ _ => intro Y a h; exact h.elim
  | pair p q ihp ihq =>
    intro Y a hX hY
    cases Y with
    | none => rw [uni_none_r]; exact hX
    | this => exact hY.elim
    | both _ _ => exact hY.elim
    | lax _ _ => exact hY.elim
    | pair p' q' =>
      by_cases e : NeedOrd.pair p q = NeedOrd.pair p' q'
      · rw [← e, uni_same]; exact hX
      · rw [uni_pair_pair e]
        simp only [NoneAt] at hX hY
        unfold consOrd
        split
        · trivial
        · simp only [NoneAt]
          refine ⟨hX.1, ?_⟩
          by_cases hc : cap a = 2
          · rw [if_pos hc] at hX hY ⊢; exact ihp _ _ hX.2 hY.2
          · rw [if_neg hc] at hX hY ⊢; exact ihq _ _ hX.2 hY.2

/-- A shape `%none` at an axis agrees with the path to the axis. -/
theorem agr_of_noneAt : ∀ (X : NeedOrd) (a : Nat), NoneAt X a → Agr X (pathO a) := by
  intro X
  induction X with
  | none => intro a _; exact Agr.none_l _
  | this => intro a h; exact h.elim
  | both _ _ _ _ => intro a h; exact h.elim
  | lax _ _ _ _ => intro a h; exact h.elim
  | pair p q ihp ihq =>
    intro a h
    simp only [NoneAt] at h
    obtain ⟨h2, h⟩ := h
    show Agr _ (embO a NeedOrd.this)
    rw [embO_step h2]
    by_cases hc : cap a = 2
    · rw [if_pos hc] at h ⊢; simp only [Agr]; exact ⟨ihp _ h, Agr.none_r _⟩
    · rw [if_neg hc] at h ⊢; simp only [Agr]; exact ⟨Agr.none_r _, ihq _ h⟩

/-- A path agrees with itself. -/
theorem agr_path_self : ∀ (a : Nat), Agr (pathO a) (pathO a) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · show Agr (embO a NeedOrd.this) (embO a NeedOrd.this)
      rw [embO_le h1]; exact Agr.this_this
    · have h2 : 2 ≤ a := by omega
      show Agr (embO a NeedOrd.this) (embO a NeedOrd.this)
      rw [embO_step h2]
      by_cases hc : cap a = 2
      · rw [if_pos hc]; simp only [Agr]; exact ⟨ih _ (mas_lt a h2), trivial⟩
      · rw [if_neg hc]; simp only [Agr]; exact ⟨trivial, ih _ (mas_lt a h2)⟩

/-! ## `+look-ord` of free looks that part -/

/-- The union of the paths to the axes of a list, onto a shape. -/
def lkU (l : List Nat) (X : NeedOrd) : NeedOrd := l.foldl (fun acc a => uniOrd (pathO a) acc) X

/-- **`+look-ord` of looks at axes where the shape is `%none`, that part pairwise, is the union with their
paths.** -/
theorem lookFold_free : ∀ (l : List Nat) (X : NeedOrd), (∀ a ∈ l, 2 ≤ a ∧ NoneAt X a) → l.Pairwise Off →
    l.foldlM Comp.lookStep X = some (lkU l X) := by
  intro l
  induction l with
  | nil => intro X _ _; rfl
  | cons a r ih =>
    intro X hX hP
    obtain ⟨ha2, haN⟩ := hX a (by simp)
    have hP' := List.pairwise_cons.1 hP
    simp only [List.foldlM_cons, lkU, List.foldl_cons]
    have e : Comp.lookStep X a = some (uniOrd (pathO a) X) := by
      unfold Comp.lookStep
      rw [if_neg (by omega), if_neg (by omega), sureLook_free X a haN]
    rw [e]
    exact ih _ (fun b hb => ⟨(hX b (by simp [hb])).1, noneAt_uni _ _ b (hP'.1 b hb) (hX b (by simp [hb])).2⟩) hP'.2

/-! ## Unions of lists of pieces that agree -/

theorem blkA_cons {y : NeedOrd} {r : List NeedOrd} (h : PiecesA r) : blkU (y :: r) = uniOrd (blkU r) y := by
  show r.foldl (fun a x => uniOrd x a) (uniOrd y NeedOrd.none) = _
  rw [uni_none_r, blk_acts_agr h]

theorem blkU_nil : blkU [] = NeedOrd.none := rfl

/-- The union of pieces that agree pairwise is a piece, and agrees with what agrees with each. -/
theorem blkA_pc_agr : ∀ (l : List NeedOrd), PiecesA l →
    Pc (blkU l) ∧ ∀ x, (∀ y ∈ l, Agr x y) → Agr x (blkU l) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨by rw [blkU_nil]; simp [Pc], fun x _ => Agr.none_r x⟩
  | cons y r ih =>
    intro h
    have hr : PiecesA r := ⟨fun z hz => h.1 z (by simp [hz]), (List.pairwise_cons.1 h.2).2⟩
    have hy : Pc y := h.1 y (by simp)
    obtain ⟨pr, ar⟩ := ih hr
    have ayr : Agr y (blkU r) := ar y (List.pairwise_cons.1 h.2).1
    rw [blkA_cons hr]
    exact ⟨pc_uni_agr _ _ (Agr.symm ayr) pr hy,
      fun x hx => agr_uni x _ _ (ar x fun z hz => hx z (by simp [hz])) (hx y (by simp)) pr hy⟩

theorem blkA_append {l1 l2 : List NeedOrd} (h : PiecesA l2) : blkU (l1 ++ l2) = uniOrd (blkU l2) (blkU l1) := by
  show (l1 ++ l2).foldl (fun a x => uniOrd x a) NeedOrd.none = _
  rw [List.foldl_append, blk_acts_agr h]; rfl

/-- Pieces that agree, each with each and with itself. -/
def AllA (l : List NeedOrd) : Prop := (∀ x ∈ l, Pc x) ∧ ∀ x ∈ l, ∀ y ∈ l, Agr x y

theorem pairwise_of_all {α : Type} {R : α → α → Prop} : ∀ (l : List α), (∀ x ∈ l, ∀ y ∈ l, R x y) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: r, h => List.Pairwise.cons (fun y hy => h a (by simp) y (by simp [hy]))
      (pairwise_of_all r fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))

theorem AllA.pieces {l : List NeedOrd} (h : AllA l) : PiecesA l := ⟨h.1, pairwise_of_all l h.2⟩

/-- A member of a list of pieces that agree is held by the union. -/
theorem blkA_mem : ∀ (l : List NeedOrd), AllA l → ∀ x ∈ l, uniOrd x (blkU l) = blkU l := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons y r ih =>
    intro h x hx
    have hr : AllA r := ⟨fun z hz => h.1 z (by simp [hz]), fun a ha b hb => h.2 a (by simp [ha]) b (by simp [hb])⟩
    have hy : Pc y := h.1 y (by simp)
    obtain ⟨pr, ar⟩ := blkA_pc_agr r hr.pieces
    rw [blkA_cons hr.pieces]
    rcases List.mem_cons.1 hx with e | hx'
    · rw [e, uniOrd_comm (blkU r) y, uniOrd_assoc_agr y y (h.2 y (by simp) y (by simp)) hy hy, uni_same]
    · have axr : Agr x (blkU r) := ar x fun z hz => h.2 x (by simp [hx']) z (by simp [hz])
      rw [uniOrd_assoc_agr x (blkU r) axr (h.1 x (by simp [hx'])) pr, ih hr x hx']

/-- A list of pieces that agree, all in another: its union is held by the union of the other. -/
theorem blkA_sub : ∀ (l l' : List NeedOrd), AllA (l ++ l') → (∀ x ∈ l, x ∈ l') →
    uniOrd (blkU l) (blkU l') = blkU l' := by
  intro l
  induction l with
  | nil => intro l' _ _; exact uni_none_l _
  | cons y r ih =>
    intro l' h hs
    have hl' : AllA l' := ⟨fun z hz => h.1 z (by simp [hz]), fun a ha b hb => h.2 a (by simp [ha]) b (by simp [hb])⟩
    have hrl : AllA (r ++ l') :=
      ⟨fun z hz => h.1 z (by simp at hz ⊢; exact Or.inr hz),
       fun a ha b hb => h.2 a (by simp at ha ⊢; exact Or.inr ha) b (by simp at hb ⊢; exact Or.inr hb)⟩
    have hr : AllA r := ⟨fun z hz => h.1 z (by simp [hz]), fun a ha b hb => h.2 a (by simp [ha]) b (by simp [hb])⟩
    obtain ⟨pr, ar⟩ := blkA_pc_agr r hr.pieces
    have ayr : Agr y (blkU r) := ar y fun z hz => h.2 y (by simp) z (by simp [hz])
    rw [blkA_cons hr.pieces, uniOrd_comm (blkU r) y, ← uniOrd_assoc_agr y (blkU r) ayr (h.1 y (by simp)) pr,
      ih l' hrl (fun x hx => hs x (by simp [hx])), blkA_mem l' hl' y (hs y (by simp))]

/-- **Two lists of pieces that agree, with the same members, have one union.** -/
theorem blkA_ext {l l' : List NeedOrd} (h : AllA (l ++ l')) (e : ∀ x, x ∈ l ↔ x ∈ l') : blkU l = blkU l' := by
  have h' : AllA (l' ++ l) :=
    ⟨fun z hz => h.1 z (by simp at hz ⊢; exact hz.symm),
     fun a ha b hb => h.2 a (by simp at ha ⊢; exact ha.symm) b (by simp at hb ⊢; exact hb.symm)⟩
  have a := blkA_sub l l' h (fun x hx => (e x).1 hx)
  have b := blkA_sub l' l h' (fun x hx => (e x).2 hx)
  exact b.symm.trans ((uniOrd_comm _ _).trans a)

/-! ## The paths of looks that part -/

/-- The union of the paths to the axes of a list. -/
def PU (l : List Nat) : NeedOrd := blkU (l.map pathO)

theorem paths_all : ∀ {l : List Nat}, l.Pairwise Off → ∀ a ∈ l, ∀ b ∈ l, Agr (pathO a) (pathO b) := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons c r ih =>
    intro h a ha b hb
    have hc := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · rw [ea, eb]; exact agr_path_self c
    · rw [ea]; exact agr_of_noneAt _ _ (hc.1 b hb')
    · rw [eb]; exact Agr.symm (agr_of_noneAt _ _ (hc.1 a ha'))
    · exact ih hc.2 a ha' b hb'

/-- The paths to axes of a list whose members all are among axes that part. -/
theorem paths_allA {Le : List Nat} (hL : Le.Pairwise Off) {l : List Nat} (h : ∀ a ∈ l, a ∈ Le) :
    AllA (l.map pathO) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact pathO_pc a
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact paths_all hL a (h a ha) b (h b hb)

theorem lkU_eq {l : List Nat} (h : PiecesA (l.map pathO)) (X : NeedOrd) : lkU l X = uniOrd (PU l) X := by
  unfold lkU PU
  rw [← blk_acts_agr h X, List.foldl_map]

/-! ## A shape that is `%none` at an axis: its pieces are -/

theorem noneAt_of_uni : ∀ (X Y : NeedOrd) (a : Nat), Apart X Y → Pc X → Pc Y → NoneAt (uniOrd X Y) a →
    NoneAt X a ∧ NoneAt Y a := by
  intro X
  induction X with
  | none => intro Y a _ _ _ h; rw [uni_none_l] at h; exact ⟨trivial, h⟩
  | this =>
    intro Y a hA _ _ h
    cases Y with
    | none => rw [uni_none_r] at h; exact h.elim
    | _ => exact absurd hA (by simp [Apart])
  | both _ _ _ _ =>
    intro Y a hA _ _ h
    cases Y with
    | none => rw [uni_none_r] at h; exact h.elim
    | _ => exact absurd hA (by simp [Apart])
  | lax _ _ _ _ =>
    intro Y a hA _ _ h
    cases Y with
    | none => rw [uni_none_r] at h; exact h.elim
    | _ => exact absurd hA (by simp [Apart])
  | pair p q ihp ihq =>
    intro Y a hA hX hY h
    cases Y with
    | none => rw [uni_none_r] at h; exact ⟨h, trivial⟩
    | this => exact absurd hA (by simp [Apart])
    | both _ _ => exact absurd hA (by simp [Apart])
    | lax _ _ => exact absurd hA (by simp [Apart])
    | pair p' q' =>
      simp only [Apart] at hA
      obtain ⟨e, _⟩ := uni_apart_pair (Pc.norm hX) (Pc.norm hY)
      rw [e] at h
      simp only [NoneAt] at h ⊢
      simp only [Pc] at hX hY
      by_cases hc : cap a = 2
      · simp only [if_pos hc] at h ⊢
        obtain ⟨x, y⟩ := ihp p' (mas a) hA.1 hX.2.1 hY.2.1 h.2
        exact ⟨⟨h.1, x⟩, ⟨h.1, y⟩⟩
      · simp only [if_neg hc] at h ⊢
        obtain ⟨x, y⟩ := ihq q' (mas a) hA.2 hX.2.2 hY.2.2 h.2
        exact ⟨⟨h.1, x⟩, ⟨h.1, y⟩⟩

/-- The union of pieces apart is a piece, and is apart from what is apart from each. -/
theorem blkP_pc_apart : ∀ (l : List NeedOrd), Pieces l →
    Pc (blkU l) ∧ ∀ x, (∀ y ∈ l, Apart x y) → Apart x (blkU l) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨by rw [blkU_nil]; simp [Pc], fun x _ => Apart.none_r x⟩
  | cons y r ih =>
    intro h
    have hr : Pieces r := ⟨fun z hz => h.1 z (by simp [hz]), (List.pairwise_cons.1 h.2).2⟩
    have hy : Pc y := h.1 y (by simp)
    obtain ⟨pr, ar⟩ := ih hr
    have ayr : Apart y (blkU r) := ar y (List.pairwise_cons.1 h.2).1
    rw [blkU_cons h]
    exact ⟨pc_uni _ _ (Apart.symm ayr) pr hy,
      fun x hx => apart_uni x _ _ (ar x fun z hz => hx z (by simp [hz])) (hx y (by simp)) (Apart.symm ayr) pr hy⟩

theorem noneAt_blk : ∀ (l : List NeedOrd) (a : Nat), Pieces l → NoneAt (blkU l) a → ∀ n ∈ l, NoneAt n a := by
  intro l
  induction l with
  | nil => intro a _ _ n hn; cases hn
  | cons y r ih =>
    intro a h hN n hn
    have hr : Pieces r := ⟨fun z hz => h.1 z (by simp [hz]), (List.pairwise_cons.1 h.2).2⟩
    obtain ⟨pr, ar⟩ := blkP_pc_apart r hr
    have ayr : Apart y (blkU r) := ar y (List.pairwise_cons.1 h.2).1
    rw [blkU_cons h] at hN
    obtain ⟨x1, x2⟩ := noneAt_of_uni _ _ a (Apart.symm ayr) pr (h.1 y (by simp)) hN
    rcases List.mem_cons.1 hn with e | hn'
    · rw [e]; exact x2
    · exact ih a hr x1 n hn'

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.sureLook_free
#print axioms Formalization.SkaModel.RunSpec.Drv.lookFold_free
#print axioms Formalization.SkaModel.RunSpec.Drv.blkA_ext
#print axioms Formalization.SkaModel.RunSpec.Drv.noneAt_blk
