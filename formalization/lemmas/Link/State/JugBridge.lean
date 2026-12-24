import lemmas.Link.State.JugLaws
import lemmas.Link.Lib.JugOps

/-!
# The jug operations of the library links are those of the frame (track ST, run two, 2026-12-23)

`lemmas/Link/Lib/JugOps.lean` (track LIB) states its links on `Link.getJuB`, `Link.putJuB`, `Link.gasJuB`, written
there because `lemmas/Link/Lib/` cannot import `lemmas/Link/State/Jug.lean`.  They are the same functions as
`Jug.getJu`, `Jug.putJu`, `Jug.gasJu`, by definition; so the laws of `JugLaws.lean` hold of them.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Jug

open Nock Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Ana Formalization.SkaModel.Total

variable {M : Type → Type → Type} [Treap M] {κ ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq ν] [TKey ν]

theorem getJu_eq_getJuB : (getJu : M κ (M ν Unit) → κ → M ν Unit) = Link.getJuB := rfl

theorem putJu_eq_putJuB : (putJu : M κ (M ν Unit) → κ → ν → M κ (M ν Unit)) = Link.putJuB := rfl

theorem gasJu_eq_gasJuB : (gasJu : M κ (M ν Unit) → List (κ × ν) → M κ (M ν Unit)) = Link.gasJuB := rfl

/-- `+put:ju` under a fold, on the library's twin. -/
theorem memJu_gasJuB {k : κ} {v : ν} (l : List (κ × ν)) (a : M κ (M ν Unit)) :
    memJu (Link.gasJuB a l) k v ↔ memJu a k v ∨ (k, v) ∈ l :=
  memJu_gasJu l a

end Jug
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Jug.gasJu_eq_gasJuB
#print axioms Formalization.SkaModel.Jug.memJu_gasJuB
