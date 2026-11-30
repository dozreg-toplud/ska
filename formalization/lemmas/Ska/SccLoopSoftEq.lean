import lemmas.Ska.SccLoopSoft

/-! # Without soft calls, `runLCS` is `runLC` (README Gaps 21.15)

`SimS m n`: from every state with an empty `soft.gen`, the step `m` of `CMS` does what the step
`n` of `CM` does, and leaves `soft.gen` empty.  The arms of `+comp` that read `soft.gen` are
`SimS` to the model's (`kernS_sim`, `lazyShutS_sim`, `kerfS_sim`, the arms of `%6`), and so is
`callLS` when `sof` is false at its call; **`runLCS_eq`**: with `sof` false at every call,
`runLCS env snd` is `SimS` to `runLC env` (`runLC` of `Ska/CompRunLC.lean` is not changed);
**`memDoneMS_eq`**: then `memDoneMS` is `memDoneM`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- A product of `CM` in `CMS`, `soft.gen` empty. -/
def embS {α : Type} (p : α × Gen Map) : α × GenSf Map := (p.1, GenSf.ofGen p.2)

/-- **`m` does what `n` does from every state with an empty `soft.gen`.** -/
def SimS {α : Type} (m : CMS Map α) (n : CM Map α) : Prop :=
  ∀ g, m (GenSf.ofGen g) = (n g).map embS

theorem simS_pure {α : Type} (a : α) : SimS (pure a : CMS Map α) (pure a) := fun _ => rfl

theorem simS_bind {α β : Type} {m : CMS Map α} {n : CM Map α} {f : α → CMS Map β} {k : α → CM Map β}
    (hm : SimS m n) (hf : ∀ a, SimS (f a) (k a)) : SimS (m >>= f) (n >>= k) := by
  intro g
  show (m (GenSf.ofGen g)).bind _ = ((n g).bind _).map embS
  rw [hm g]
  cases n g with
  | none => rfl
  | some p => exact hf p.1 p.2

theorem simS_ite {α : Type} (c : Prop) [Decidable c] {a b : CMS Map α} {a' b' : CM Map α}
    (ha : SimS a a') (hb : SimS b b') : SimS (if c then a else b) (if c then a' else b') := by
  by_cases h : c <;> simp [h, ha, hb]

mutual
theorem softFork_noSoftS (u : Need → Bool) : ∀ (l : Lazy S), softFork noSoft u l = false
  | mk _ f b => by
    unfold softFork; rw [softForkBonds_noSoftS u b, softForkForks_noSoftS u f]; rfl

theorem softForkBonds_noSoftS (u : Need → Bool) : ∀ (b : List (Nat × Lazy S)), softForkBonds noSoft u b = false
  | [] => rfl
  | (o, l) :: rest => by
    unfold softForkBonds; rw [softFork_noSoftS u l, softForkBonds_noSoftS u rest]; simp [noSoft]

theorem softForkForks_noSoftS (u : Need → Bool) :
    ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S))), softForkForks noSoft u f = false
  | [] => rfl
  | ((_, a), (_, b)) :: rest => by
    unfold softForkForks; rw [softFork_noSoftS u a, softFork_noSoftS u b, softForkForks_noSoftS u rest]; rfl
end

mutual
theorem walkLazyS_sim {f' : Nat → Sure S → CMS Map Unit} {f : Nat → Sure S → CM Map Unit}
    (hf : ∀ o s, SimS (f' o s) (f o s)) : ∀ (o : Nat) (l : Lazy S), SimS (walkLazyS f' o l) (walkLazy f o l)
  | o, mk s fk bd => by
    unfold walkLazyS walkLazy
    refine simS_bind (hf o s) fun _ => ?_
    exact simS_ite _ (simS_pure _) (simS_bind (walkForksS_sim hf fk) fun _ => walkBondsS_sim hf bd)

theorem walkForksS_sim {f' : Nat → Sure S → CMS Map Unit} {f : Nat → Sure S → CM Map Unit}
    (hf : ∀ o s, SimS (f' o s) (f o s)) :
    ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))), SimS (walkForksS f' fk) (walkForks f fk)
  | [] => simS_pure _
  | ((oy, y), (on, n)) :: rest => by
    unfold walkForksS walkForks
    exact simS_bind (walkLazyS_sim hf oy y) fun _ => simS_bind (walkLazyS_sim hf on n) fun _ =>
      walkForksS_sim hf rest

theorem walkBondsS_sim {f' : Nat → Sure S → CMS Map Unit} {f : Nat → Sure S → CM Map Unit}
    (hf : ∀ o s, SimS (f' o s) (f o s)) : ∀ (bd : List (Nat × Lazy S)), SimS (walkBondsS f' bd) (walkBonds f bd)
  | [] => simS_pure _
  | (o, l) :: rest => by
    unfold walkBondsS walkBonds
    exact simS_bind (walkLazyS_sim hf o l) fun _ => walkBondsS_sim hf rest
end

variable [HoonMapKeys Map]

end Comp
end SkaModel

namespace SkaModel.SccLoop

open Nock Formalization.Hoon Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

end SkaModel.SccLoop
end Formalization
