import proofs.Sound.Workers.Mask
import proofs.Model.Ska.CutInput

namespace Formalization.SkaModel.Worker

open Nock Comp Formalization.Compiler
variable {Map : Type → Type} [HoonMap Map]

theorem number_append (xs ys : List Nat) (i : Nat) (m : Map Nat) :
    number (xs ++ ys) i m = number ys (i + xs.length) (number xs i m) := by
  induction xs generalizing i m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, number, ih, List.length_cons]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

theorem number_skip {x : Nat} {xs : List Nat} (hx : x ∉ xs) (i : Nat) (m : Map Nat) :
    HoonMap.get (number xs i m) x = HoonMap.get m x := by
  induction xs generalizing i m with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [number, ih hx.2, HoonMap.get_put, ite_eq_right hx.1]

theorem number_index {x k : Nat} {xs : List Nat} (hd : xs.Nodup) (h : xs[k]? = some x)
    (i : Nat) (m : Map Nat) : HoonMap.get (number xs i m) x = some (i + k) := by
  induction xs generalizing k i m with
  | nil => simp at h
  | cons y ys ih =>
    obtain ⟨hy, hd⟩ := List.nodup_cons.mp hd
    cases k with
    | zero =>
      simp at h
      subst x
      rw [number, number_skip hy, HoonMap.get_put, ite_eq_left rfl]
      rfl
    | succ k =>
      rw [number, ih hd (by simpa using h : ys[k]? = some x)]
      congr 1
      omega

variable (use : Nat → Bool)

/-- The gate's two counters coincide with the original width and the
retained width. The output map numbers retained keys in traversal order. -/
theorem cutLoop_eq (n : NeedOrd) (i w : Nat) (m : Map Nat) :
    cutLoop use n i w m = (cutInput use n i).map fun c =>
      (c.need, c.next, w + c.keys.length, number c.keys w m) := by
  induction n generalizing i w m with
  | none | both | lax => rfl
  | this => cases h : use i <;> simp [cutLoop, cutInput, h, number]
  | pair a b ih₁ ih₂ =>
    rw [cutLoop, ih₁, cutInput]
    cases h : cutInput use a i with
    | none => rfl
    | some x =>
      simp only [Option.map_some, bind, Option.bind_some, ih₂]
      cases g : cutInput use b x.next with
      | none => rfl
      | some y => simp [number_append, Nat.add_assoc]

theorem cut_keys {n : NeedOrd} {i : Nat} {c : Cut} (hc : cutInput use n i = some c) :
    i ≤ c.next ∧ c.keys.Nodup ∧ ∀ k, k ∈ c.keys ↔ i ≤ k ∧ k < c.next ∧ use k = true := by
  induction n generalizing i c with
  | none => simp [cutInput] at hc; subst c; simp; omega
  | this =>
    cases h : use i <;> simp [cutInput, h] at hc <;> subst c <;>
      simp <;> intro k <;> by_cases he : k = i <;> (try simp [he, h]) <;> omega
  | both | lax => simp [cutInput] at hc
  | pair a b ih₁ ih₂ =>
    simp only [cutInput, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    obtain ⟨ix, dx, mx⟩ := ih₁ hx
    obtain ⟨xy, dy, my⟩ := ih₂ hy
    refine ⟨Nat.le_trans ix xy, List.nodup_append.mpr ⟨dx, dy, ?_⟩, ?_⟩
    · intro k h₁ l h₂ he
      subst l
      exact Nat.not_lt_of_ge ((my k).mp h₂).1 ((mx k).mp h₁).2.1
    · intro k
      simp only [List.mem_append, mx, my]
      cases hu : use k <;> simp <;> omega

end Formalization.SkaModel.Worker

namespace Formalization.SkaModel.Worker
open Nock Comp Formalization.Compiler
variable (use : Nat → Bool)

/-- The rename keys are the selected positions in the original vector. -/
theorem cut_positions {n : NeedOrd} {s : Noun} {args : List Noun} {i : Nat} {c : Cut}
    (hc : cutInput use n i = some c) (hs : SkaModel.split n s = some args) :
    c.keys = select use i (List.range' i args.length) := by
  induction n generalizing s args i c with
  | none =>
    simp [cutInput] at hc
    simp [SkaModel.split] at hs
    subst c args
    rfl
  | this =>
    simp [SkaModel.split] at hs
    subst args
    cases h : use i <;> simp [cutInput, h] at hc <;> subst c <;> simp [select, h]
  | both | lax => simp [cutInput] at hc
  | pair a b ih₁ ih₂ =>
    cases s with
    | atom => simp [SkaModel.split] at hs
    | cell h t =>
      simp only [cutInput, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨xs, ha, ys, hb, rfl⟩ := hs
      have hn := (cut_split use hx ha).1
      simp only [List.length_append, ← List.range'_append_1, select_append, List.length_range',
        ih₁ hx ha, ih₂ hy hb, hn]

theorem select_subset (ys : List α) (p : Nat) : select use p ys ⊆ ys := by
  induction ys generalizing p with
  | nil => exact List.Subset.refl _
  | cons y ys ih =>
    rw [select]
    split
    · exact List.cons_subset_cons _ (ih _)
    · exact List.Subset.trans (ih _) (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem select_index {xs : List α} {i k j : Nat}
    (h : (select use i (List.range' i xs.length))[j]? = some k) :
    (select use i xs)[j]? = xs[k-i]? := by
  induction xs generalizing i j with
  | nil => simp [select] at h
  | cons a xs ih =>
    cases hi : use i <;> simp [List.range', select, hi] at h ⊢
    · have hlo := (List.mem_range'_1.mp (select_subset use _ _ (List.mem_of_getElem? h))).1
      rw [show k-i = k-(i+1)+1 by omega, List.getElem?_cons_succ]
      exact ih h
    · cases j with
      | zero => simp at h; subst k; simp
      | succ j =>
        simp only [List.getElem?_cons_succ] at h ⊢
        have hlo := (List.mem_range'_1.mp (select_subset use _ _ (List.mem_of_getElem? h))).1
        rw [show k-i = k-(i+1)+1 by omega, List.getElem?_cons_succ]
        exact ih h

end Formalization.SkaModel.Worker
