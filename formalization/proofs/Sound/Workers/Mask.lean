import proofs.Model.Ska.WorkerMask
import proofs.Sound.Optimizer.NeedCount

namespace Formalization.SkaModel.Worker
open Nock Comp Formalization.Compiler

variable {α β : Type} (use : Nat → Bool)

theorem select_append (xs ys : List α) (i : Nat) :
    select use i (xs ++ ys) = select use i xs ++ select use (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [select]
  | cons x xs ih =>
    simp only [List.cons_append, select, ih, List.length_cons]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]
    split <;> rfl

theorem select_map (f : α → β) (xs : List α) (i : Nat) :
    select use i (xs.map f) = (select use i xs).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, select, ih]; split <;> rfl

theorem select_size (xs : List α) (i : Nat) : (select use i xs).length ≤ xs.length := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := ih (i+1)
    simp only [select, List.length_cons]
    split
    · simp only [List.length_cons]; omega
    · omega

theorem keptBy_length {xs : List (Option Nat)} {ps : List Nat} {ys}
    (h : keptBy use xs ps = some ys) :
    xs.length = ps.length ∧ ys.length = (ps.filter use).length := by
  induction xs generalizing ps ys with
  | nil => cases ps <;> simp [keptBy] at *; subst ys; simp
  | cons x xs ih =>
    cases ps with
    | nil => simp [keptBy] at h
    | cons p ps =>
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp (by rw [keptBy] at h; exact h)
      obtain ⟨a,b⟩ := ih hr
      cases e : use p <;> simp [e, a, b]

private theorem cons_split {a b : NeedOrd} {h t : Noun} {xs ys : List Noun}
    (ha : SkaModel.split a h = some xs) (hb : SkaModel.split b t = some ys) :
    SkaModel.split (consOrd a b) (C h t) = some (xs ++ ys) := by
  unfold consOrd
  split
  · next e =>
      obtain ⟨rfl, rfl⟩ := e
      simp [SkaModel.split] at ha hb
      subst xs ys
      rfl
  · simp [SkaModel.split, ha, hb]

/-- The filtered caller and the trimmed worker agree, including the case
where two omitted subtrees collapse to a single `%none`. -/
theorem cut_split {n : NeedOrd} {s : Noun} {args : List Noun} {i : Nat} {c : Cut}
    (hc : cutInput use n i = some c) (hs : SkaModel.split n s = some args) :
    c.next = i + args.length ∧ c.keys.length = (select use i args).length ∧
    SkaModel.split c.need s = some (select use i args) := by
  induction n generalizing i c s args with
  | none =>
    simp [cutInput] at hc
    simp [SkaModel.split] at hs
    subst c args
    exact ⟨rfl,rfl,rfl⟩
  | this =>
    simp [SkaModel.split] at hs
    subst args
    cases e : use i <;> simp [cutInput, e] at hc <;> subst c <;> simp [select, e, SkaModel.split]
  | both | lax => simp [cutInput] at hc
  | pair a b ih₁ ih₂ =>
    cases s with
    | atom => simp [SkaModel.split] at hs
    | cell h t =>
      simp only [cutInput, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨xs, ha, ys, hb, rfl⟩ := hs
      obtain ⟨hn, hk, hsplit⟩ := ih₁ hx ha
      obtain ⟨tn, tk, tsplit⟩ := ih₂ hy hb
      rw [select_append, ← hn]
      exact ⟨by simp [tn, hn, Nat.add_assoc], by simp [hk, tk], cons_split hsplit tsplit⟩

theorem cut_count {n : NeedOrd} {s : Noun} {args : List Noun} {c : Cut}
    (hc : cutInput use n 0 = some c) (hs : SkaModel.split n s = some args) :
    countArgs n = some c.next ∧ countArgs c.need = some c.keys.length ∧ c.keys.length ≤ c.next := by
  obtain ⟨hn, hk, hsplit⟩ := cut_split use hc hs
  rw [hn, Nat.zero_add, hk]
  exact ⟨Opt.split_count _ _ _ hs, Opt.split_count _ _ _ hsplit, select_size use _ _⟩

end Formalization.SkaModel.Worker
