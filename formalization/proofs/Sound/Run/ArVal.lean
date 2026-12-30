import proofs.Sound.Optimizer.BellsPasses

/-! # Facts about the value that a step of the compile hands back

The family "the counts of the calls" (`proofs/Sound/Run/Ar*.lean`) carries a predicate of the blocks through the
compile; at two places it needs a fact about a value: the registers that `+need-ord-alloc-regs` gives, and the
registers that `+rewrite-par` gives.  `Val Q f` says that every value the step `f` hands back has `Q`. -/

namespace Formalization.SkaModel.AR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-- A fact about the value that a step hands back. -/
def Val {σ α : Type} (Q : α → Prop) (f : StateT σ Option α) : Prop := ∀ s a s', f s = some (a, s') → Q a

theorem Val.pure {σ α : Type} {Q : α → Prop} {a : α} (h : Q a) : Val Q (Pure.pure a : StateT σ Option α) :=
  fun s b s' e => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; exact h

theorem Val.none {σ α : Type} {Q : α → Prop} : Val Q (fun _ => Option.none : StateT σ Option α) :=
  fun _ _ _ e => nomatch e

theorem Val.bind {σ α β : Type} {Q : β → Prop} {R : α → Prop} {f : StateT σ Option α} {k : α → StateT σ Option β}
    (hf : Val R f) (hk : ∀ a, R a → Val Q (k a)) : Val Q (f >>= k) := fun s b s' e => by
  have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
  cases hfs : f s with
  | none => rw [hfs] at e'; exact nomatch e'
  | some p => rw [hfs] at e'; exact hk p.1 (hf s p.1 p.2 hfs) p.2 b s' e'

theorem Val.any {σ α : Type} {f : StateT σ Option α} : Val (fun _ => True) f := fun _ _ _ _ => trivial

theorem Val.liftS {α : Type} {Q : α → Prop} {f : CM Map α} (h : Val Q f) : Val Q (Comp.liftS f) := fun s a s' e => by
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 e
  cases e; exact h _ _ _ hp

theorem val_mapM {σ α β : Type} {f : α → StateT σ Option β} {γ : Type} {p : α → γ} {q : β → γ}
    (h : ∀ a, Val (fun b => q b = p a) (f a)) : ∀ l : List α, Val (fun l' => l'.map q = l.map p) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact Val.pure rfl
  | a :: l => by
    rw [List.mapM_cons]
    exact Val.bind (h a) fun b hb => Val.bind (val_mapM h l) fun bs hbs => Val.pure (by simp [hb, hbs])

/-- `+rewrite-par` keeps the number of registers. -/
theorem val_rewritePar (rr : Nat → RM Map Nat) (v : List Nat) :
    Val (fun v' => v'.length = v.length) (Comp.rewritePar rr v) := fun s a s' e => by
  have h := val_mapM (f := rr) (p := fun _ => ()) (q := fun _ => ()) (fun _ => fun _ _ _ _ => rfl) v s a s' e
  simpa using congrArg List.length h

end Formalization.SkaModel.AR
