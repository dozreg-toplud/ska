import lemmas.Link.L2Base
import lemmas.Total.RegFast

/-!
# Raw nouns: `*`, `^`, `spot`, and the arms that take one (helper k4)

`*`, `^` and `spot` need no Lean side: the model's type is `Noun`.  Here are two models on raw nouns.

* `softSpotN`: `+soft-spot`.  It is WORD FOR WORD `Compiler.softSpotF` with `atomList`, `pintShape`
  (`lemmas/Compiler/SoftSpot.lean`), which stands in a module that imports `Compiler/FolLoopLink.lean`, and that
  module does not build on this tree.  When it builds again the entry can name `softSpotF`.
* `safeR`: `+safe` with its product.  The model of the registration (`Total.safeN`) keeps only whether `+safe` gives
  a value; `safeN_eq` says that the two agree, so the link of `+safe` serves `+fast-parent`.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-! ## `+soft-spot` -/

/-- A list of atoms ending in `~` (`Compiler.atomList`). -/
def atomListN : Noun → Bool
  | Noun.atom 0 => true
  | Noun.cell (Noun.atom _) t => atomListN t
  | _ => false

/-- `?=(pint tel)`: `[[@ @] [@ @]]` (`Compiler.pintShape`). -/
def pintShapeN : Noun → Bool
  | Noun.cell (Noun.cell (Noun.atom _) (Noun.atom _)) (Noun.cell (Noun.atom _) (Noun.atom _)) => true
  | _ => false

/-- `+soft-spot`.  TWIN of `Compiler.softSpotF` (`lemmas/Compiler/SoftSpot.lean`), with `atomListN`, `pintShapeN` for its
`atomList`, `pintShape`: that file imports `lemmas/Compiler/FolLoopLink.lean`, which does not build on this tree.
TO BE DELETED when the original can be imported. -/
def softSpotN : Noun → Option Noun
  | Noun.cell h t => if pintShapeN t && atomListN h then some (C h t) else none
  | Noun.atom _ => none

/-- The loop of `+soft-spot` over `hed`: the unit of the path (it never crashes: the outer option is always there). -/
def spotLoop : Noun → Option (Option Noun)
  | Noun.atom 0 => some (some (A 0))
  | Noun.cell (Noun.atom k) t =>
    match spotLoop t with
    | none => none
    | some none => some none
    | some (some r) => some (some (C (A k) r))
  | _ => some none

/-- The loop rebuilds `hed`. -/
theorem spotLoop_eq (h : Noun) : spotLoop h = some (if atomListN h then some h else none) := by
  match h with
  | Noun.atom 0 => rfl
  | Noun.atom (k + 1) => rfl
  | Noun.cell (Noun.cell a b) t => rfl
  | Noun.cell (Noun.atom k) t =>
    rw [spotLoop, spotLoop_eq t, atomListN]
    cases atomListN t <;> rfl

/-! ## The shape of a raw noun -/

theorem wut_ne_one (a : Noun) : (¬wut a = Noun.atom 1) = (∃ h t, a = Noun.cell h t) := by
  cases a <;> simp [wut, A]
theorem wut_ne_zero (a : Noun) : (¬wut a = Noun.atom 0) = (∃ k, a = Noun.atom k) := by
  cases a <;> simp [wut, A]
theorem wut_eq_one (a : Noun) : (wut a = Noun.atom 1) = (∃ k, a = Noun.atom k) := by
  cases a <;> simp [wut, A]
theorem wut_eq_zero (a : Noun) : (wut a = Noun.atom 0) = (∃ h t, a = Noun.cell h t) := by
  cases a <;> simp [wut, A]

theorem not_cell_eq (a : Noun) : (∀ h t, ¬a = Noun.cell h t) = (∃ k, a = Noun.atom k) := by
  cases a <;> simp

/-! ## `+safe` -/

/-- `+safe` (Hoon 990): `[nomm prod]` of a formula that cannot crash and calls nothing. -/
def safeR : Noun → Option (Noun × Noun)
  | Noun.cell (Noun.cell a b) (Noun.cell c d) =>
    match safeR (Noun.cell a b) with
    | none => none
    | some p => match safeR (Noun.cell c d) with
      | none => none
      | some q => some (C p.1 q.1, C p.2 q.2)
  | Noun.cell (Noun.atom 1) p => some (C (A 1) p, p)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom a) (Noun.cell x y)) =>
    if stopTag a then
      match safeR (Noun.cell x y) with
      | none => none
      | some p => some (C (A 11) (C (A a) (C p.1 (C x y))), p.2)
    else none
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom a) (Noun.cell u v)) (Noun.cell x y)) =>
    if stopTag a then
      match safeR (Noun.cell u v) with
      | none => none
      | some h => match safeR (Noun.cell x y) with
        | none => none
        | some p => some (C (A 11) (C (C (A a) h.1) (C p.1 (C x y))), p.2)
    else none
  | _ => none

/-- The model of the registration asks only whether `+safe` gives a value. -/
theorem safeN_eq (f : Noun) : Total.safeN f = (safeR f).isSome := by
  fun_induction safeR f <;> simp_all [Total.safeN]

end Link
end Formalization

#print axioms Formalization.Link.spotLoop_eq
#print axioms Formalization.Link.safeN_eq
