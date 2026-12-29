import proofs.Sound.Workers.Plan

/-!
# Recovering the input of a trimmed call

The stored layout folds a pair with two dead children to %none. That is
enough to count the operands, but it forgets that the subject had to be a
cell. The logical layout keeps that pair. Its split succeeds exactly when
the caller could produce the original list, with the retained operands
in their original order.
-/
namespace Formalization.SkaModel.Worker
open Nock Comp Formalization.Compiler
set_option autoImplicit false

variable (use : Nat → Bool)

def guardInput : NeedOrd → Nat → NeedOrd
  | .none, _ => .none
  | .this, i => if use i then .this else .none
  | .pair a b, i => .pair (guardInput a i) (guardInput b (i + (countArgs a).getD 0))
  | n, _ => n

theorem guard_split {n : NeedOrd} (h : Tree n) (i : Nat) (s : Noun) :
    SkaModel.split (guardInput use n i) s =
      (SkaModel.split n s).map (select use i) := by
  induction h generalizing i s with
  | empty => rfl
  | leaf => cases e : use i <;> simp [guardInput,e,SkaModel.split,select]
  | @pair a b _ _ ih jh =>
    cases s with
    | atom => rfl
    | cell x y =>
      simp only [guardInput,SkaModel.split,ih,jh]
      cases hx : SkaModel.split a x with
      | none => rfl
      | some xs =>
        rw [Opt.split_count _ _ _ hx]
        cases SkaModel.split b y with
        | none => rfl
        | some ys => exact (congrArg some (select_append use xs ys i)).symm

theorem guard_iff {n : NeedOrd} (h : Tree n) {s : Noun} {vs : List Noun} {i : Nat} :
    SkaModel.split (guardInput use n i) s = some vs ↔
      ∃ args, SkaModel.split n s = some args ∧ select use i args = vs := by
  rw [guard_split use h, Option.map_eq_some_iff]

theorem guard_cut {n : NeedOrd} (h : Tree n) {s : Noun} {vs : List Noun} {i : Nat} {c : Cut}
    (hc : cutInput use n i = some c) (hs : SkaModel.split (guardInput use n i) s = some vs) :
    SkaModel.split c.need s = some vs ∧ c.keys.length = vs.length := by
  obtain ⟨args,ha,rfl⟩ := (guard_iff use h).mp hs
  obtain ⟨_,hk,he⟩ := cut_split use hc ha
  exact ⟨he,hk⟩

/-- Forgetting the guard is irreversible, even at a single cell. -/
theorem empty_pair (a : Nat) :
    cutInput (fun _ => false) (.pair .this .this) 0 = some ⟨.none,2,[]⟩ ∧
    SkaModel.split .none (A a) = some [] ∧
    SkaModel.split (guardInput (fun _ => false) (.pair .this .this) 0) (A a) = none :=
  ⟨rfl,rfl,rfl⟩

end Formalization.SkaModel.Worker
