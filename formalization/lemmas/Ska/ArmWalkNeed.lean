import lemmas.Ska.CompLazyRun

/-!
# One walk of the need loops of `+comp` for every step predicate closed under their steps (track M16)

The need loops of `+comp` (`+must`, `+split-need`, `+split-sure`, the loop of `+into-need`, `+into-sure`,
`+copy-need-make-ops`, the loop of `+sure-require-look`, `+crash-need`, the loop of `+mede`, the loop of
`+kern-need`, `+need-ord-alloc-regs`) are made of five steps: `pure`, `bind`, a crash, `+re`, and `+add-ops` at
the block they fill.  A predicate `P E` on steps (`E`: the labels where a step may write) that holds of those
five holds of the loops, by ONE walk each.  Eight tracks walked them for their own predicate, line for line the
same (`QM`, `SimM`, `KC`, `KD`, `KT`, `KB`, `FB`, `KSB`; the census `open_composites.py` of track M16); six are
now instances (`QM`, `SimM`, `KC`, `KD`, `KT`, `FB`; `Ska/ArmWalk.lean` has the walks over lazy needs and the
arms).  `KB` (`Glue/GuardArms.lean`) and `KSB` (`Glue/SplitDefRun.lean`) ask of `+add-ops` a fact of its ops
(`NoSplit`, `SDBody`) that `QuietSteps.addOps` does not carry, so their need loops stay their own.

* `BindSteps P` (`pure`, `bind`, a crash; in `StateT σ Option` for any `σ`, so the soft loops in `CMS` use it too,
  `Ska/ArmWalkSoft.lean`, track M21) and `QuietSteps P`, which extends it with `+re` and `+add-ops`.
* `bs_ite`, `bs_liftO`, `bs_foldl`, `bs_foldlM`: `if`, `liftO`, the folds.
* `splitSure_bind`, `intoSure_bind`: `+split-sure` and `+into-sure` as binds.
* Track M30: the walks `qs_*` of `QuietSteps` are now one-liners of the walks of `GoodSteps` (`Ska/ArmWalkPost.lean`,
  `qs_goodSteps`), so the need loops are walked once.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The laws of a step predicate `P E` that every walk needs**: `pure`, `bind` and a crash (`E`: the labels where
a step may write), in the monad `StateT σ Option` (`CM` at `σ = Gen`, `CMS` at `σ = GenSf`, track M21). -/
structure BindSteps {σ : Type} (P : (Nat → Prop) → (α : Type) → StateT σ Option α → Prop) : Prop where
  pure : ∀ {α : Type} {E : Nat → Prop} (a : α), P E α (pure a)
  bind : ∀ {α β : Type} {E : Nat → Prop} {m : StateT σ Option α} {f : α → StateT σ Option β}, P E α m →
    (∀ a, P E β (f a)) → P E β (m >>= f)
  fail : ∀ {α : Type} {E : Nat → Prop}, P E α (fun _ => Option.none)

/-- **The laws of a step predicate `P E` that the need loops need**: those of `BindSteps`, `+re`, and `+add-ops`
at a label of `E`. -/
structure QuietSteps (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) : Prop extends BindSteps P where
  re : ∀ {E : Nat → Prop}, P E Nat re
  addOps : ∀ {E : Nat → Prop} {o : Nat} (ops : List Pole), E o → P E Unit (addOps o ops)

/-- `+split-sure` as a bind. -/
theorem splitSure_bind (sur : Sure S) (o : Nat) : (splitSure sur o : CM Map (Sure S × Sure S)) =
    (liftO (splitLok sur.lok) >>= fun l => splitNeed sur.ned o >>= fun n =>
      pure ((⟨n.1, l.1⟩, ⟨n.2, l.2⟩) : Sure S × Sure S)) := by
  funext g
  unfold splitSure liftO
  rw [bind_apply]
  cases splitLok sur.lok with
  | none => rfl
  | some l =>
    show _ = (splitNeed sur.ned o g).bind _
    cases splitNeed sur.ned o g <;> rfl

/-- `+into-sure` as a bind. -/
theorem intoSure_bind (axe : Nat) (sur : Sure S) (o : Nat) : (intoSure axe sur o : CM Map (Sure S × Sure S)) =
    (liftO (intoLok axe sur.lok) >>= fun l => intoNeed axe sur.ned o >>= fun n =>
      pure ((⟨n.1, l.1⟩, ⟨n.2, if axe = 1 then l.2 else HoonSet.put l.2 axe⟩) : Sure S × Sure S)) := by
  funext g
  unfold intoSure liftO
  rw [bind_apply]
  cases intoLok axe sur.lok with
  | none => rfl
  | some l =>
    show _ = (intoNeed axe sur.ned o g).bind _
    cases intoNeed axe sur.ned o g <;> rfl

section Bind
variable {σ : Type} {P : (Nat → Prop) → (α : Type) → StateT σ Option α → Prop} (C : BindSteps P)
include C

theorem bs_ite {α : Type} {E : Nat → Prop} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : P E α a)
    (hb : P E α b) : P E α (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A `foldl` of steps that keep `P`. -/
theorem bs_foldl {α β : Type} {E : Nat → Prop} (f : StateT σ Option α → β → StateT σ Option α)
    (hf : ∀ acc b, P E α acc → P E α (f acc b)) :
    ∀ (l : List β) (acc : StateT σ Option α), P E α acc → P E α (l.foldl f acc)
  | [], _, h => h
  | b :: l, acc, h => bs_foldl f hf l (f acc b) (hf acc b h)

/-- A `foldlM` of steps that keep `P`. -/
theorem bs_foldlM {α β : Type} {E : Nat → Prop} {f : α → β → StateT σ Option α} (hf : ∀ a b, P E α (f a b)) :
    ∀ (l : List β) (a : α), P E α (l.foldlM f a : StateT σ Option α)
  | [], a => by rw [List.foldlM_nil]; exact C.pure a
  | b :: l, a => by rw [List.foldlM_cons]; exact C.bind (hf a b) fun a' => bs_foldlM hf l a'

end Bind

theorem bs_liftO {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : BindSteps P) {α : Type} {E : Nat → Prop}
    (x : Option α) : P E α (liftO x) := by
  cases x with
  | none => exact C.fail
  | some a => exact C.pure a

end Comp
end SkaModel
end Formalization
