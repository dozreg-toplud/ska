import proofs.Model.Ska.SccLoopSoftFin
import proofs.Model.Ska.CoerceSoft

/-!
# A map that holds what an association list holds

Some model functions of the soft calls keep a table as an ASSOCIATION LIST (the first match is the last put)
where the Hoon has a map `(map @ ..)`.  The noun of a list is not the noun of a treap, so a link of such an arm
restates the function on a map of atom keys (the class `HoonMap`, at the instance `TreapMap Hoon.mugF` in the links).
This file has the relation between the two:

* `MapOf m l`: the map answers every key as `List.lookup` of the list does.  It asks NOTHING of the
  list (no order, duplicate keys allowed: `List.lookup` reads the first match, `+put:by` overwrites).
* `OptRel R`: two results of partial functions both crash, or both return related values; `OptRel.bind` composes them.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-- The map `m` holds what the association list `l` holds: every key is answered as by `List.lookup`. -/
def MapOf {ν : Type} (m : Map ν) (l : List (Nat × ν)) : Prop := ∀ k, HoonMap.get m k = l.lookup k

/-- Two results of partial functions: both crash, or both return and the values are related. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => R a b
  | Option.none, Option.none => True
  | _, _ => False

theorem OptRel.bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : Option α} {y : Option β}
    {f : α → Option γ} {g : β → Option δ} (h : OptRel R x y) (hf : ∀ a b, R a b → OptRel Q (f a) (g b)) :
    OptRel Q (x.bind f) (y.bind g) := by
  cases x <;> cases y <;> simp [OptRel] at h ⊢
  exact hf _ _ h

end Link
end Formalization
